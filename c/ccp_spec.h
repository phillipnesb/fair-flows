/* A copy in C, made by hand, of the three Lean definitions guardToolCallSpec, routeAidSpec and
   routeAidDonorSpec (CosmicCovenant/Protocol/FFI.lean). c/cbmc_harness.c and c/selftest.c compare
   c/ccp.c with it. No tool compares this copy with the Lean text: read the two side by side. A
   mistake made both here and in ccp.c would pass both. DiffTest.lean does without this file: it
   compares ccp.c with the Lean definitions themselves, but only on test cases.

   The arithmetic of the natural numbers is done in unsigned 128-bit integers. The inputs are
   below 2^64 and every intermediate value is below 2^66, so nothing wraps. `% WMOD` is
   MachineWord.ofNat, reduction modulo 2^64. Requires GCC or Clang (64-bit). */
#ifndef CCP_SPEC_H
#define CCP_SPEC_H
typedef __SIZE_TYPE__ size_t;
typedef unsigned char uint8_t;
typedef unsigned __int128 u128;

uint8_t ccp_guard_tool_call(size_t, size_t, size_t, size_t, size_t, size_t, size_t, size_t,
                            size_t, size_t, size_t);
size_t ccp_route_aid(size_t, size_t, size_t, size_t, size_t);
size_t ccp_route_aid_donor(size_t, size_t, size_t);
typedef struct { size_t donor, recipient; } ccp_accounts;
ccp_accounts ccp_move(size_t, size_t, size_t, size_t, size_t);

#define WMOD ((u128)1 << 64) /* 2 ^ bits for 64-bit size_t */

static u128 tsub(u128 a, u128 b) { return a >= b ? a - b : 0; } /* ℕ truncated subtraction */
static u128 mn(u128 a, u128 b) { return a < b ? a : b; }
static u128 mx(u128 a, u128 b) { return a > b ? a : b; }

/* Abstract.halfGap */
static u128 half_gap(u128 x, u128 y) { return (y + 2 <= x) ? (x - y) / 2 : 0; }

/* FFI.effectiveTransfer (maxWord = 2^64 - 1) */
static u128 eff(u128 df, u128 rf, u128 fm) {
  return mn(mn(tsub(df, fm), half_gap(df, rf)), tsub(WMOD - 1, rf));
}

/* FFI.routeAidSpec */
static u128 spec_route(u128 df, u128 rf, u128 sh, u128 fm, u128 gm) {
  return mx(fm, tsub(rf + eff(df, rf, fm), tsub(sh, gm))) % WMOD;
}

/* FFI.routeAidDonorSpec */
static u128 spec_donor(u128 df, u128 rf, u128 fm) { return tsub(df, eff(df, rf, fm)) % WMOD; }

/* FFI.guardToolCallSpec */
static int spec_guard(u128 cf, u128 ch, u128 id, u128 sh, u128 bn, u128 sn, u128 pn, u128 fm,
                      u128 hm, u128 xm, u128 gm) {
  return id <= cf && ch + sh < WMOD && bn + sn < WMOD && fm <= tsub(cf, id) &&
         tsub(ch + sh, gm) <= hm && tsub(bn + sn, pn) <= bn && sn <= pn && sh <= xm;
}

#endif
