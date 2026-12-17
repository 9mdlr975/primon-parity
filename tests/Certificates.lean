import PrimonParity

/-!
# Regression checks for certificate rejection

The Boolean verifiers must reject changes of sign, incorrect integer
bounds, missing primes and out-of-domain Taylor inputs.
-/

namespace PrimonParity.Tests
open Fixed Prefix.Cache

-- Changing the sign at a fine endpoint must fail.
example : Claim.check .negative .rational 60
    (Box.point (16689876492133457708276253116187275583706702 * 10^17)) = false := by
  decide +kernel

example : Claim.check .positive .gaussian 60
    (Box.point (14631362450331257187804335426931752811116308 * 10^17)) = false := by
  decide +kernel

-- The full length and half-width restrictions are checked by the kernel.
example : Fixed.allowed (Box.integer 2) 61 = false := by decide +kernel
example : Fixed.allowed ⟨S,2*S⟩ 25 = false := by decide +kernel

-- A one-unit change to a cache endpoint invalidates it.
private def shifted (a : Box) : Box := ⟨a.lo + 1,a.hi⟩

example : checkTable (fun j => shifted (cached .eta 2 j)) .eta 2 1 = false := by
  decide +kernel

example : RealQuadratic.verify
    (fun i j => shifted (RealQuadratic.segment 0 j (RealQuadratic.sample i) 24))
    0 24 1 = false := by
  decide +kernel

-- A composite entry, a skipped prime and a false root bound.
example : Prefix.Cache.verify 0 [(2,logLo 2),(3,logLo 3),(4,logLo 4)] = false := by
  decide +kernel

example : Prefix.Cache.verify 0 [(2,logLo 2),(5,logLo 5)] = false := by decide +kernel

example : accepts 0 256 500000000000000001 = false := by decide +kernel

end PrimonParity.Tests
