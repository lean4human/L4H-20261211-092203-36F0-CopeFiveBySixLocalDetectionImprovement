import Target
import GeneralNS

/-- Cope’s five-by-six detection-efficiency bound can be improved to 13/30. -/
theorem wishpool_solution : wishpool_target_prop := by
  change ∃ eta : ℝ, 3/7 < eta ∧ eta ≤ 1 ∧ ∀ p : Detection.Box,
    Detection.isNoSignalling p → Detection.isLocal (Detection.lossy eta p)
  exact ⟨(13:ℝ)/30, by norm_num, by norm_num, Detection.allNS⟩
