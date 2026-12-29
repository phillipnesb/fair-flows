/* Reference C code for three definitions of CosmicCovenant/Protocol/FFI.lean:
     ccp_guard_tool_call   guardToolCallSpec
     ccp_route_aid         routeAidSpec, the recipient after one move
     ccp_route_aid_donor   routeAidDonorSpec, the donor after one move
   and ccp_move, which returns the last two together. No + or - here wraps around: every sum is
   tested, or known to fit, before it is formed. */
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

/* 1 if all eight tests pass, else 0. It only compares the numbers it is given. In Lean they are
   called current_f, current_harm, impact_delta, shock, b, s, p, f_min, h_max, xi_max, gamma. */
uint8_t ccp_guard_tool_call(size_t cf, size_t ch, size_t id, size_t sh, size_t bn,
                            size_t sn, size_t pn, size_t fm, size_t hm, size_t xm,
                            size_t gm) {
  return id <= cf
      && ch <= SIZE_MAX - sh             /* ch + sh < 2^w */
      && bn <= SIZE_MAX - sn             /* bn + sn < 2^w */
      && fm <= cf - id
      && sub_trunc(ch + sh, gm) <= hm
      && sub_trunc(bn + sn, pn) <= bn    /* the same as sn <= pn; the Lean text has both */
      && sn <= pn
      && sh <= xm;
}

/* One move: a donor holding df gives t = min(df - fm, (df - rf) / 2) to a recipient holding rf.
   Here fm is the floor, a negative difference counts as 0, and halves are rounded down. Then a
   shock takes sh units from the recipient, less the first gm units, which a buffer absorbs.

   1. One move is two calls, and both need the holdings from BEFORE the move. Storing one result
      and passing it to the other call is wrong: 40 and 12 with floor 10 should become 26 and 26,
      but donor first gives 26 and 19, and recipient first gives 33 and 26. Use ccp_move.
   2. The recipient's result is never below the floor. A recipient that is still below it after
      receiving t is lifted to it, and nobody gives those units: 12 and 0 with floor 10 become 10
      and 10, so 8 units are created. (Without the lifting, as in guardedShift of the Lean library,
      they become 10 and 2.) For the same reason no shock takes a recipient below the floor.
   The total stays the same whenever rf >= fm and sh <= gm (routeAid_pair_total in FFI.lean). */
size_t ccp_route_aid(size_t df, size_t rf, size_t sh, size_t fm, size_t gm) {
  size_t funded = rf + effective_transfer(df, rf, fm);
  return max_sz(fm, sub_trunc(funded, sub_trunc(sh, gm)));
}

size_t ccp_route_aid_donor(size_t df, size_t rf, size_t fm) {
  return df - effective_transfer(df, rf, fm);
}

/* Both results of one move. */
typedef struct { size_t donor, recipient; } ccp_accounts;

ccp_accounts ccp_move(size_t df, size_t rf, size_t sh, size_t fm, size_t gm) {
  ccp_accounts after = {ccp_route_aid_donor(df, rf, fm), ccp_route_aid(df, rf, sh, fm, gm)};
  return after;
}
