import PercolationIR.WalkData
import PercolationIR.WalkBounds

/-! Two unconditional integer-to-real certificates. In each dimension the
kernel checks a finite prefix, the coefficient tests valid for the entire
remaining half-line, and the last three integer inequalities. -/
namespace PercolationIR.WalkCertified
open WalkReturn WalkBounds WalkData

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem nine : ReturnBounds 9 1.067746086381 1.067746086382 1.239873031021 := by
  have h := certify (l := 1067746086381) (u := 1067746086382) (z := 1239873031021)
    (T := 1000000000000) (by decide) (by decide) tests9 WalkPrefix.verify9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem ten : ReturnBounds 10 1.05954374 1.05954375 1.20560749 := by
  have h := certify (l := 105954374) (u := 105954375) (z := 120560749)
    (T := 100000000) (by decide) (by decide) tests10 WalkPrefix.verify10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end PercolationIR.WalkCertified
