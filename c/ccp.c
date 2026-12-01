/* Reference C implementation of the Cosmic Covenant C ABI (pointer-width size_t).
   Mirrors guardToolCallSpec / routeAidSpec / routeAidDonorSpec without ever
   overflowing: every addition is guarded so it stays below 2^w. */
/* Compiler built-ins instead of <stdint.h>/<stddef.h>, so the file builds with toolchains that
   ship no C library headers (e.g. the clang bundled with recent Lean releases). */
typedef __SIZE_TYPE__ size_t;
typedef unsigned char uint8_t;
#define SIZE_MAX __SIZE_MAX__

static size_t sub_trunc(size_t a, size_t b) { return a >= b ? a - b : 0; }
static size_t min_sz(size_t a, size_t b) { return a < b ? a : b; }
static size_t max_sz(size_t a, size_t b) { return a > b ? a : b; }

/* halfGap(df, rf) = (rf + 2 <= df) ? (df - rf) / 2 : 0, without computing rf + 2. */
static size_t half_gap(size_t df, size_t rf) {
  return (df >= 2 && rf <= df - 2) ? (df - rf) / 2 : 0;
}

static size_t effective_transfer(size_t df, size_t rf, size_t fm) {
  size_t t = min_sz(sub_trunc(df, fm), half_gap(df, rf));
  return min_sz(t, SIZE_MAX - rf);
}

uint8_t ccp_guard_tool_call(size_t cf, size_t ch, size_t id, size_t sh, size_t bn,
                            size_t sn, size_t pn, size_t fm, size_t hm, size_t xm,
                            size_t gm) {
  return id <= cf
      && ch <= SIZE_MAX - sh             /* ch + sh < 2^w */
      && bn <= SIZE_MAX - sn             /* bn + sn < 2^w */
      && fm <= cf - id
      && sub_trunc(ch + sh, gm) <= hm
      && sub_trunc(bn + sn, pn) <= bn
      && sn <= pn
      && sh <= xm;
}

size_t ccp_route_aid(size_t df, size_t rf, size_t sh, size_t fm, size_t gm) {
  size_t funded = rf + effective_transfer(df, rf, fm);
  return max_sz(fm, sub_trunc(funded, sub_trunc(sh, gm)));
}

size_t ccp_route_aid_donor(size_t df, size_t rf, size_t fm) {
  return df - effective_transfer(df, rf, fm);
}
