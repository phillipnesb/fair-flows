/* CBMC harnesses for c/ccp.c, run by scripts/cbmc.sh. The first three show that a function of
   ccp.c returns what its counterpart in c/ccp_spec.h returns; the last one is about ccp_move. All
   hold for all 2^64 values of every argument: the arguments are left open (nondet_size_t), and the
   code has no loops. With --unsigned-overflow-check, CBMC also shows that no + or - wraps around.

   ccp_spec.h is a C copy, made by hand, of the Lean definitions. CBMC compares two C programs; it
   does not read the Lean text. */
#include "ccp_spec.h"

size_t nondet_size_t(void);

void harness_route(void) {
  size_t df = nondet_size_t(), rf = nondet_size_t(), sh = nondet_size_t();
  size_t fm = nondet_size_t(), gm = nondet_size_t();
  __CPROVER_assert((u128)ccp_route_aid(df, rf, sh, fm, gm) == spec_route(df, rf, sh, fm, gm),
                   "ccp_route_aid = spec_route of ccp_spec.h");
}

void harness_donor(void) {
  size_t df = nondet_size_t(), rf = nondet_size_t(), fm = nondet_size_t();
  __CPROVER_assert((u128)ccp_route_aid_donor(df, rf, fm) == spec_donor(df, rf, fm),
                   "ccp_route_aid_donor = spec_donor of ccp_spec.h");
}

/* Compared without "!= 0": Lean reads the result as a Bool, so it has to be exactly 0 or 1. */
void harness_guard(void) {
  size_t cf = nondet_size_t(), ch = nondet_size_t(), id = nondet_size_t();
  size_t sh = nondet_size_t(), bn = nondet_size_t(), sn = nondet_size_t();
  size_t pn = nondet_size_t(), fm = nondet_size_t(), hm = nondet_size_t();
  size_t xm = nondet_size_t(), gm = nondet_size_t();
  __CPROVER_assert(ccp_guard_tool_call(cf, ch, id, sh, bn, sn, pn, fm, hm, xm, gm) ==
                       spec_guard(cf, ch, id, sh, bn, sn, pn, fm, hm, xm, gm),
                   "ccp_guard_tool_call = spec_guard of ccp_spec.h");
}

void harness_move(void) {
  size_t df = nondet_size_t(), rf = nondet_size_t(), sh = nondet_size_t();
  size_t fm = nondet_size_t(), gm = nondet_size_t();
  ccp_accounts after = ccp_move(df, rf, sh, fm, gm);
  __CPROVER_assert(after.donor == ccp_route_aid_donor(df, rf, fm) &&
                       after.recipient == ccp_route_aid(df, rf, sh, fm, gm),
                   "ccp_move = both functions");
  __CPROVER_assert(rf < fm || sh > gm || (u128)after.donor + after.recipient == (u128)df + rf,
                   "ccp_move keeps the total if rf >= fm and sh <= gm");
}
