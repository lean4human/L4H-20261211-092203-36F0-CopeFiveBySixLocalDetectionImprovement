import CertificateFacts
import Model

namespace Detection

noncomputable def mass (c : Certificate) (i : Fin c.terms.length) : ℝ :=
  ((c.terms.get i).weight : ℝ) / (c.total : ℝ)

noncomputable def massOf (c : Certificate) (f : Rectangle → Bool) : ℝ :=
  ∑ i : Fin c.terms.length, if f (c.terms.get i) then mass c i else 0

theorem mass_nonneg (c : Certificate) (i : Fin c.terms.length) : 0 ≤ mass c i := by
  unfold mass
  positivity

theorem massOf_eq (c : Certificate) (f : Rectangle → Bool) : massOf c f = (weightSum c.terms f : ℝ) / (c.total : ℝ) := by
  unfold massOf
  rw [weightSum_eq_sum, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  unfold mass
  by_cases h : f c.terms[i.val] <;> simp [h]

theorem mass_total (c : Certificate) (h : valid c = true) : (∑ i, mass c i) = 1 := by
  have hc : (c.total : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (valid_total c h))
  have hm := massOf_eq c (fun _ => true)
  rw [valid_mass c h, div_self hc] at hm
  simpa [massOf] using hm

theorem mass_left (c : Certificate) (h : valid c = true) (x : Fin 5) :
    massOf c (fun r => bit r.alice x) = 13/30 := by
  rw [massOf_eq]
  have hc : (c.total : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (valid_total c h))
  have he : (30:ℝ) * (weightSum c.terms (fun r => bit r.alice x) : ℝ) = 13*(c.total:ℝ) := by exact_mod_cast valid_left c h x
  apply (div_eq_iff hc).2
  linarith

theorem mass_right (c : Certificate) (h : valid c = true) (y : Fin 6) :
    massOf c (fun r => bit r.bob y) = 13/30 := by
  rw [massOf_eq]
  have hc : (c.total : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (valid_total c h))
  have he : (30:ℝ) * (weightSum c.terms (fun r => bit r.bob y) : ℝ) = 13*(c.total:ℝ) := by exact_mod_cast valid_right c h y
  apply (div_eq_iff hc).2
  linarith

theorem mass_both (c : Certificate) (h : valid c = true) (x : Fin 5) (y : Fin 6) :
    massOf c (fun r => bit r.alice x && bit r.bob y) = (13/30)^2 := by
  rw [massOf_eq]
  have hc : (c.total : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (valid_total c h))
  have he : (900:ℝ) * (weightSum c.terms (fun r => bit r.alice x && bit r.bob y) : ℝ) = 169*(c.total:ℝ) := by exact_mod_cast valid_both c h x y
  apply (div_eq_iff hc).2
  norm_num at *
  linarith

theorem mass_leftOnly (c : Certificate) (f g : Rectangle → Bool) :
    massOf c (fun r => f r && !g r) = massOf c f - massOf c (fun r => f r && g r) := by
  unfold massOf
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases hf : f c.terms[i.val] <;> cases hg : g c.terms[i.val] <;> simp [hf,hg]

theorem mass_rightOnly (c : Certificate) (f g : Rectangle → Bool) :
    massOf c (fun r => !f r && g r) = massOf c g - massOf c (fun r => f r && g r) := by
  unfold massOf
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases hf : f c.terms[i.val] <;> cases hg : g c.terms[i.val] <;> simp [hf,hg]

theorem mass_neither (c : Certificate) (f g : Rectangle → Bool) :
    massOf c (fun r => !f r && !g r) = (∑ i, mass c i) - massOf c f - massOf c g + massOf c (fun r => f r && g r) := by
  unfold massOf
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases hf : f c.terms[i.val] <;> cases hg : g c.terms[i.val] <;> simp [hf,hg]

def output (detect base flip : Bool) : Option Bool := if detect then some (base != flip) else none

def event (a b a' b' : Option Bool) : ℝ := if a=a' ∧ b=b' then 1 else 0

noncomputable def average (dA dB u v : Bool) (a b : Option Bool) : ℝ :=
  (event (output dA u false) (output dB v false) a b + event (output dA u true) (output dB v true) a b)/2

theorem average_formula (dA dB u v : Bool) (a b : Option Bool) :
    average dA dB u v a b = match a,b with
    | some a, some b => if dA && dB && ((a != b) == (u != v)) then 1/2 else 0
    | some _, none => if dA && !dB then 1/2 else 0
    | none, some _ => if !dA && dB then 1/2 else 0
    | none, none => if !dA && !dB then 1 else 0 := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases dA <;> cases dB <;> cases u <;> cases v <;> norm_num [average, event, output]

end Detection
