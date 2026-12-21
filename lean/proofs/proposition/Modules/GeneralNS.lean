import PairAlgebra
import Marginals

namespace Detection

abbrev Input := Fin 5 ⊕ Fin 6
abbrev PairInput := Fin 5 × Fin 6
abbrev FixedMask := Input → Bool
abbrev ParityMask := PairInput → Bool

noncomputable def biases (p : Box) : Input → ℝ := Sum.elim (biasA p) (biasB p)
noncomputable def parityThreshold (p : Box) (xy : PairInput) : ℝ :=
  theta (biasA p xy.1) (biasB p xy.2) (p xy.1 xy.2 (signA p xy.1) (signB p xy.2))

theorem biases_bounds (p : Box) (hp : isNoSignalling p) (i : Input) : 0≤biases p i ∧ biases p i≤1 := by
  cases i with
  | inl x => exact biasA_bounds p hp x
  | inr y => exact biasB_bounds p hp y

theorem parityThreshold_facts (p : Box) (hp : isNoSignalling p) (x : Fin 5) (y : Fin 6) :
    (0≤parityThreshold p (x,y) ∧ parityThreshold p (x,y)≤1) ∧
    (biasA p x+biasB p y)/2+(1-max (biasA p x) (biasB p y))*parityThreshold p (x,y)/2 = p x y (signA p x) (signB p y) :=
  theta_facts _ _ _ (biasA_bounds p hp x) (biasB_bounds p hp y) (joint_bounds p hp x y)

noncomputable def fixedWeight (p : Box) : FixedMask → ℝ := maskWeight (biases p)
noncomputable def parityWeight (p : Box) : ParityMask → ℝ := maskWeight (parityThreshold p)

noncomputable def component (p : Box) (mn : FixedMask × ParityMask) : Box :=
  partialBox (fun x => mn.1 (Sum.inl x)) (fun y => mn.1 (Sum.inr y)) (signA p) (signB p)
    (fun x y => parityFrom (signA p x) (signB p y) (mn.2 (x,y)))

noncomputable def jointWeight (p : Box) (mn : FixedMask × ParityMask) : ℝ := fixedWeight p mn.1 * parityWeight p mn.2

theorem jointWeight_total (p : Box) : ∑ mn,jointWeight p mn=1 := by
  rw [Fintype.sum_prod_type]
  simp [jointWeight, fixedWeight,parityWeight,← Finset.mul_sum, mask_total]

theorem binary_table_eq (p q : Bool → Bool → ℝ) (sa sb : Bool)
    (htp : ∑ a : Bool,∑ b : Bool,p a b=1) (htq : ∑ a : Bool,∑ b : Bool,q a b=1)
    (hA : ∑ b : Bool,p sa b=∑ b : Bool,q sa b)
    (hB : ∑ a : Bool,p a sb=∑ a : Bool,q a sb) (hJ : p sa sb=q sa sb) : p=q := by
  funext a b
  cases sa <;> cases sb <;> cases a <;> cases b <;> simp only [Fintype.sum_bool] at * <;> linarith

theorem mixture_decomposition (p : Box) (hp : isNoSignalling p) : p = mixture (jointWeight p) (component p) := by
  classical
  funext x y
  let A : FixedMask → Bool := fun m => m (Sum.inl x)
  let B : FixedMask → Bool := fun m => m (Sum.inr y)
  let Z : ParityMask → Bool := fun n => n (x,y)
  let w := fixedWeight p
  let v := parityWeight p
  let q := pairMix w v A B Z (signA p x) (signB p y)
  have hq : (mixture (jointWeight p) (component p)) x y = q := by
    funext a b
    unfold mixture
    rw [Fintype.sum_prod_type]
    rfl
  rw [hq]
  have hw : ∑ m,w m=1 := mask_total _
  have hv : ∑ n,v n=1 := mask_total _
  have ha : prob w A = biasA p x := mask_single (biases p) (biases_bounds p hp) (Sum.inl x)
  have hb : prob w B = biasB p y := mask_single (biases p) (biases_bounds p hp) (Sum.inr y)
  have hab : prob w (fun m => A m && B m) = min (biasA p x) (biasB p y) :=
    mask_both (biases p) (biases_bounds p hp) (Sum.inl x) (Sum.inr y)
  have hz : prob v Z = parityThreshold p (x,y) :=
    mask_single (parityThreshold p) (fun xy => (parityThreshold_facts p hp xy.1 xy.2).1) (x,y)
  have hn : prob w (fun m => !A m && !B m) = 1-max (biasA p x) (biasB p y) := by
    rw [prob_neither,hw,ha,hb,hab]
    rcases le_total (biasA p x) (biasB p y) with h|h
    · rw [min_eq_left h,max_eq_right h]; ring
    · rw [min_eq_right h,max_eq_left h]; ring
  apply binary_table_eq _ _ (signA p x) (signB p y)
  · exact hp.2.1 x y
  · exact pairMix_total _ _ _ _ _ _ _ hw hv
  · rw [marginalA_at p hp x y]
    unfold q
    rw [pairMix_left _ _ _ _ _ _ _ hw hv,ha]
  · rw [marginalB_at p hp x y]
    unfold q
    rw [pairMix_right _ _ _ _ _ _ _ hw hv,hb]
  · unfold q
    rw [pairMix_sign _ _ _ _ _ _ _ hw hv,ha,hb,hn,hz]
    exact (parityThreshold_facts p hp x y).2.symm

theorem allNS (p : Box) (hp : isNoSignalling p) : isLocal (lossy (13/30) p) := by
  rw [mixture_decomposition p hp]
  apply local_mixture (13/30) (jointWeight p) (component p)
  · intro mn
    exact mul_nonneg (maskWeight_nonneg _ _) (maskWeight_nonneg _ _)
  · exact jointWeight_total p
  · intro mn
    exact local_partial _ _ _ _ _

end Detection
