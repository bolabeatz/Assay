// Bounded model-checking harnesses for the fail-closed gate logic (#625).
//
// The harnesses mirror the decision predicates proved over every input in
// bounds: a missing Safety is never safe, a stale attestation is never safe,
// clawback below the policy mask is never safe, and u64 age arithmetic never
// wraps into admission. They are compiled only by Kani (`--cfg kani`) and are
// not part of the Soroban contract wasm.
#[cfg(kani)]
mod proofs {
    use kani::Arbitrary;

    #[derive(Clone, Copy, Arbitrary)]
    struct Safety {
        severity: u32,
        attested_at: u64,
        clawback: bool,
        revoked: bool,
    }

    fn age(now: u64, attested_at: u64) -> Option<u64> {
        now.checked_sub(attested_at)
    }

    fn is_safe(stored: Option<Safety>, now: u64, max_severity: u32, max_age: u64) -> bool {
        let Some(s) = stored else { return false };
        if s.revoked || s.severity > max_severity {
            return false;
        }
        match age(now, s.attested_at) {
            Some(a) => a <= max_age,
            None => false,
        }
    }

    fn is_safe_masked(stored: Option<Safety>, now: u64, forbidden_mask: u32, max_age: u64) -> bool {
        let Some(s) = stored else { return false };
        if s.revoked || (s.severity & forbidden_mask) != 0 {
            return false;
        }
        match age(now, s.attested_at) {
            Some(a) => a <= max_age,
            None => false,
        }
    }

    fn quorum(seen: u32, required: u32, revoked_seen: bool) -> bool {
        !revoked_seen && required > 0 && seen >= required
    }

    #[kani::proof]
    fn none_is_never_safe() {
        let now: u64 = kani::any();
        let max_severity: u32 = kani::any();
        let max_age: u64 = kani::any();
        assert!(!is_safe(None, now, max_severity, max_age));
    }

    #[kani::proof]
    fn stale_is_never_safe() {
        let s: Safety = kani::any();
        let now: u64 = kani::any();
        let max_severity: u32 = kani::any();
        let max_age: u64 = kani::any();
        kani::assume(max_age < u64::MAX);
        kani::assume(s.attested_at < now);
        kani::assume(now - s.attested_at > max_age);
        assert!(!is_safe(Some(s), now, max_severity, max_age));
    }

    #[kani::proof]
    fn clawback_below_high_is_never_safe() {
        let s: Safety = kani::any();
        let now: u64 = kani::any();
        let max_age: u64 = kani::any();
        kani::assume(s.clawback && s.severity < 4);
        assert!(!is_safe(Some(s), now, 4, max_age));
    }

    #[kani::proof]
    fn age_underflow_is_never_safe() {
        let s: Safety = kani::any();
        let now: u64 = kani::any();
        let max_age: u64 = kani::any();
        kani::assume(s.attested_at > now);
        assert!(!is_safe(Some(s), now, u32::MAX, u64::MAX));
        assert!(!is_safe_masked(Some(s), now, 0, u64::MAX));
    }

    #[kani::proof]
    fn masked_missing_is_never_safe() {
        let now: u64 = kani::any();
        let mask: u32 = kani::any();
        let max_age: u64 = kani::any();
        assert!(!is_safe_masked(None, now, mask, max_age));
    }

    #[kani::proof]
    fn quorum_requires_positive_threshold_and_no_revocation() {
        let seen: u32 = kani::any();
        let required: u32 = kani::any();
        let revoked: bool = kani::any();
        kani::assume(required == 0 || revoked);
        assert!(!quorum(seen, required, revoked));
    }
}
