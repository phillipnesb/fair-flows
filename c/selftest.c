/* Portable self-test of c/ccp.c against the Lean specifications (transcribed in ccp_spec.h).
   Needs only a 64-bit GCC or Clang and no C library headers:
     cc -O2 -o selftest c/selftest.c c/ccp.c && ./selftest
   Checks every combination of boundary values for the two routing functions, then millions of
   pseudo-random cases (fixed seed) biased towards 0 and 2^64 - 1, where overflow bugs live.
   Exit status 0 = no mismatch. CBMC (scripts/cbmc.sh) proves the same equalities for ALL inputs. */
#include "ccp_spec.h"
int printf(const char *, ...);

static unsigned long long state = 0x9E3779B97F4A7C15ULL;
static size_t rnd(void) {                       /* xorshift64*, deterministic */
  state ^= state >> 12; state ^= state << 25; state ^= state >> 27;
  return (size_t)(state * 0x2545F4914F6CDD1DULL);
}
static const size_t edges[] = {0, 1, 2, 3, 4, 5, 9, 10, 12, 14, 20, 26, 40, (size_t)1 << 32,
  ((size_t)1 << 63) - 1, (size_t)1 << 63, ((size_t)1 << 63) + 1, ~(size_t)0 - 4, ~(size_t)0 - 3,
  ~(size_t)0 - 2, ~(size_t)0 - 1, ~(size_t)0};
#define NE (sizeof(edges) / sizeof(edges[0]))
static size_t pick(void) {
  size_t r = rnd();
  switch (r & 3) {
    case 0: return edges[(r >> 2) % NE];
    case 1: return (r >> 2) & 63;
    case 2: return ~(size_t)0 - ((r >> 2) & 63);
    default: return rnd();
  }
}

int main(void) {
  if (sizeof(size_t) != 8) { printf("selftest: requires 64-bit size_t\n"); return 2; }
  unsigned long long cases = 0, bad = 0;
  /* exhaustive over boundary values */
  for (size_t a = 0; a < NE; a++) for (size_t b = 0; b < NE; b++) for (size_t c = 0; c < NE; c++) {
    cases++; bad += (u128)ccp_route_aid_donor(edges[a], edges[b], edges[c]) != spec_donor(edges[a], edges[b], edges[c]);
    for (size_t d = 0; d < NE; d++) for (size_t e = 0; e < NE; e++) {
      size_t df = edges[a], rf = edges[b], sh = edges[c], fm = edges[d], gm = edges[e];
      cases++; bad += (u128)ccp_route_aid(df, rf, sh, fm, gm) != spec_route(df, rf, sh, fm, gm);
    }
  }
  /* pseudo-random, boundary-biased */
  for (int i = 0; i < 2000000; i++) {
    size_t df = pick(), rf = pick(), sh = pick(), fm = pick(), gm = pick();
    cases += 2;
    bad += (u128)ccp_route_aid(df, rf, sh, fm, gm) != spec_route(df, rf, sh, fm, gm);
    bad += (u128)ccp_route_aid_donor(df, rf, fm) != spec_donor(df, rf, fm);
    size_t g[11];
    for (int k = 0; k < 11; k++) g[k] = pick();
    cases++;
    bad += (ccp_guard_tool_call(g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8], g[9], g[10]) != 0) !=
           spec_guard(g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8], g[9], g[10]);
  }
  /* the running example of the report: donor 40 helps recipient 12 above floor 10 */
  cases += 2;
  bad += ccp_route_aid(40, 12, 1, 10, 4) != 26;
  bad += ccp_route_aid_donor(40, 12, 10) != 26;
  printf("selftest: %llu cases, %llu mismatches\n", cases, bad);
  return bad != 0;
}
