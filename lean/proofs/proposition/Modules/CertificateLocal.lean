import LocalRectangle

namespace Detection

def certPattern (c : Certificate) : Pattern := fun x y => entry c.cols x y

def response (r : Rectangle) (b : Bool) : Strategy :=
  (fun x => output (bit r.alice x) (bit r.aliceValue x) b,
   fun y => output (bit r.bob y) (bit r.bobValue y) b)

noncomputable def averageAt (r : Rectangle) (x : Fin 5) (y : Fin 6) (a b : Option Bool) : ℝ :=
  average (bit r.alice x) (bit r.bob y) (bit r.aliceValue x) (bit r.bobValue y) a b

theorem weighted_mass (c : Certificate) (f : Rectangle → Bool) (t : ℝ) :
    (∑ i : Fin c.terms.length, mass c i * (if f (c.terms.get i) then t else 0)) = massOf c f * t := by
  unfold massOf
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hf : f c.terms[i.val] <;> simp [hf]

theorem conclusive_average (c : Certificate) (h : valid c = true) (r : Rectangle) (hr : r ∈ c.terms)
    (x : Fin 5) (y : Fin 6) (a b : Bool) :
    averageAt r x y (some a) (some b) =
      if bit r.alice x && bit r.bob y then pr (certPattern c) x y a b else 0 := by
  rw [averageAt, average_formula]
  by_cases ha : bit r.alice x = true <;> by_cases hb : bit r.bob y = true
  · have he := valid_parity c h r hr x y ha hb
    simp [ha,hb,he,pr,certPattern]
  · simp [hb]
  · simp [ha]
  · simp [ha]

theorem expected_average (c : Certificate) (h : valid c = true) (x : Fin 5) (y : Fin 6)
    (a b : Option Bool) :
    (∑ i, mass c i * averageAt (c.terms.get i) x y a b) = lossy (13/30) (pr (certPattern c)) x y a b := by
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [averageAt, average_formula, lossy]
      rw [weighted_mass c (fun r => !bit r.alice x && !bit r.bob y) 1, mul_one, mass_neither, mass_total c h, mass_left c h, mass_right c h, mass_both c h]
      norm_num
    | some b =>
      simp only [averageAt, average_formula, lossy, pr_marginal_right]
      rw [weighted_mass c (fun r => !bit r.alice x && bit r.bob y) (1/2), mass_rightOnly, mass_right c h, mass_both c h]
      norm_num
  | some a =>
    cases b with
    | none =>
      simp only [averageAt, average_formula, lossy, pr_marginal_left]
      rw [weighted_mass c (fun r => bit r.alice x && !bit r.bob y) (1/2), mass_leftOnly, mass_left c h, mass_both c h]
      norm_num
    | some b =>
      calc
        _ = ∑ i : Fin c.terms.length, mass c i * (if bit (c.terms.get i).alice x && bit (c.terms.get i).bob y then pr (certPattern c) x y a b else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [conclusive_average c h _ (List.get_mem _ _)]
        _ = _ := by rw [weighted_mass c (fun r => bit r.alice x && bit r.bob y) (pr (certPattern c) x y a b),mass_both c h]; rfl

theorem local_certificate (c : Certificate) (h : valid c = true) :
    isLocal (lossy (13/30) (pr (certPattern c))) := by
  classical
  let w : Fin c.terms.length × Bool → ℝ := fun ib => mass c ib.1 / 2
  let s : Fin c.terms.length × Bool → Strategy := fun ib => response (c.terms.get ib.1) ib.2
  apply local_of_ensemble w s
  · intro ib
    exact div_nonneg (mass_nonneg c ib.1) (by norm_num)
  · rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin c.terms.length, mass c i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [w]
        ring
      _ = 1 := mass_total c h
  · intro x y a b
    rw [← expected_average c h x y a b, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.sum_bool]
    unfold w s indicator response averageAt average event
    ring

end Detection
