import Model

namespace Detection

def leftMarginal (p : Box) (x : Fin 5) (a : Bool) : ℝ := ∑ b : Bool,p x 0 a b

def rightMarginal (p : Box) (y : Fin 6) (b : Bool) : ℝ := ∑ a : Bool,p 0 y a b

noncomputable def majority (a : Bool → ℝ) : Bool := by
  classical
  exact decide (1/2 ≤ a true)

theorem majority_bounds (a : Bool → ℝ) (h : ∀ b,0≤a b) (ht : ∑ b,a b=1) :
    1/2 ≤ a (majority a) ∧ a (majority a) ≤ 1 := by
  classical
  rw [Fintype.sum_bool] at ht
  unfold majority
  by_cases h' : (1:ℝ)/2≤a true
  · have hd : decide ((1:ℝ)/2≤a true) = true := decide_eq_true_eq.mpr h'
    rw [hd]
    exact ⟨h',by linarith [h false]⟩
  · have hd : decide ((1:ℝ)/2≤a true) = false := decide_eq_false_iff_not.mpr h'
    rw [hd]
    constructor <;> linarith [h true]

noncomputable def signA (p : Box) (x : Fin 5) : Bool := majority (leftMarginal p x)
noncomputable def signB (p : Box) (y : Fin 6) : Bool := majority (rightMarginal p y)

noncomputable def biasA (p : Box) (x : Fin 5) : ℝ := 2*leftMarginal p x (signA p x)-1
noncomputable def biasB (p : Box) (y : Fin 6) : ℝ := 2*rightMarginal p y (signB p y)-1

theorem biasA_bounds (p : Box) (hp : isNoSignalling p) (x : Fin 5) : 0≤biasA p x ∧ biasA p x≤1 := by
  have h := majority_bounds (leftMarginal p x) (fun a => Finset.sum_nonneg (fun b _ => hp.1 x 0 a b)) (hp.2.1 x 0)
  unfold biasA signA
  constructor <;> linarith [h.1,h.2]

theorem biasB_bounds (p : Box) (hp : isNoSignalling p) (y : Fin 6) : 0≤biasB p y ∧ biasB p y≤1 := by
  have ht : ∑ b,rightMarginal p y b=1 := by unfold rightMarginal; rw [Finset.sum_comm]; exact hp.2.1 0 y
  have h := majority_bounds (rightMarginal p y) (fun b => Finset.sum_nonneg (fun a _ => hp.1 0 y a b)) ht
  unfold biasB signB
  constructor <;> linarith [h.1,h.2]

theorem marginalA_at (p : Box) (hp : isNoSignalling p) (x : Fin 5) (y : Fin 6) :
    ∑ b : Bool,p x y (signA p x) b=(1+biasA p x)/2 := by
  rw [hp.2.2.1 x y 0 (signA p x)]
  unfold biasA leftMarginal
  ring

theorem marginalB_at (p : Box) (hp : isNoSignalling p) (x : Fin 5) (y : Fin 6) :
    ∑ a : Bool,p x y a (signB p y)=(1+biasB p y)/2 := by
  rw [hp.2.2.2 x 0 y (signB p y)]
  unfold biasB rightMarginal
  ring

theorem binary_lower (p : Bool→Bool→ℝ) (ha hb : Bool) (ht : ∑ a : Bool, ∑ b : Bool,p a b=1) (hn : ∀ a b,0≤p a b) :
    (∑ b : Bool,p ha b)+(∑ a : Bool,p a hb)-1≤p ha hb := by
  cases ha <;> cases hb <;> simp only [Fintype.sum_bool] at * <;> linarith [hn true true,hn true false,hn false true,hn false false]

theorem joint_bounds (p : Box) (hp : isNoSignalling p) (x : Fin 5) (y : Fin 6) :
    (biasA p x + biasB p y)/2 ≤ p x y (signA p x) (signB p y) ∧
      2*p x y (signA p x) (signB p y) ≤ 1+min (biasA p x) (biasB p y) := by
  have hA := marginalA_at p hp x y
  have hB := marginalB_at p hp x y
  have hl := binary_lower (p x y) (signA p x) (signB p y) (hp.2.1 x y) (hp.1 x y)
  rw [hA,hB] at hl
  have ha := Finset.single_le_sum (fun b (_ : b ∈ (Finset.univ : Finset Bool)) => hp.1 x y (signA p x) b) (Finset.mem_univ (signB p y))
  have hb := Finset.single_le_sum (fun a (_ : a ∈ (Finset.univ : Finset Bool)) => hp.1 x y a (signB p y)) (Finset.mem_univ (signA p x))
  rw [hA] at ha
  rw [hB] at hb
  constructor
  · linarith
  · by_cases h : biasA p x≤biasB p y
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right (le_of_not_ge h)]; linarith

noncomputable def theta (u v t : ℝ) : ℝ := if 1-max u v=0 then 0 else (2*t-u-v)/(1-max u v)

theorem theta_facts (u v t : ℝ) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (ht : (u+v)/2≤t ∧ 2*t≤1+min u v) : (0≤theta u v t ∧ theta u v t≤1) ∧
      (u+v)/2+(1-max u v)*theta u v t/2=t := by
  have hd : 0≤1-max u v := sub_nonneg.mpr (max_le hu.2 hv.2)
  have hsum : max u v+min u v=u+v := by
    rcases le_total u v with h|h
    · rw [max_eq_right h,min_eq_left h]; ring
    · rw [max_eq_left h,min_eq_right h]
  have hn : 0≤2*t-u-v := by linarith [ht.1]
  have hm : 2*t-u-v≤1-max u v := by linarith [ht.2]
  unfold theta
  by_cases h : 1-max u v=0
  · simp [h]
    linarith
  · rw [ite_eq_right h]
    have hpos := lt_of_le_of_ne hd (Ne.symm h)
    refine ⟨⟨div_nonneg hn hd,(div_le_iff₀ hpos).2 (by simpa using hm)⟩,?_⟩
    field_simp
    ring

end Detection
