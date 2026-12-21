import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace Detection

variable {ι : Type}

noncomputable def mask (u : ι → ℝ) (t : ℝ) (i : ι) : Bool := by
  classical
  exact decide (t ≤ u i)

def cell (u : ι → ℝ) (m : ι → Bool) : Set ℝ := Ioc 0 1 ∩ {t | mask u t=m}

noncomputable def maskWeight (u : ι → ℝ) (m : ι → Bool) : ℝ := (volume (cell u m)).toReal

theorem mask_true (u : ι → ℝ) (t : ℝ) (i : ι) : mask u t i = true ↔ t ≤ u i := by
  classical
  simp [mask]

theorem cell_measurable [Fintype ι] (u : ι → ℝ) (m : ι → Bool) : MeasurableSet (cell u m) := by
  have he : {t : ℝ | mask u t=m} = ⋂ i : ι, if m i then Iic (u i) else Ioi (u i) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
    constructor <;> intro ht i
    · cases hm : m i with
      | true => simp [← mask_true]; exact (ht i).trans hm
      | false =>
        have hf : mask u t i=false := (ht i).trans hm
        have hn : ¬ t≤u i := fun h => by rw [(mask_true u t i).mpr h] at hf; contradiction
        simp [lt_of_not_ge hn]
    · cases hm : m i with
      | true =>
        have hi : t≤u i := by simpa [hm] using ht i
        exact (mask_true u t i).mpr hi
      | false =>
        have hi : u i<t := by simpa [hm] using ht i
        cases hh : mask u t i
        · rfl
        · exact False.elim ((not_le_of_gt hi) ((mask_true u t i).mp hh))
  unfold cell
  rw [he]
  apply measurableSet_Ioc.inter
  apply MeasurableSet.iInter
  intro i
  split <;> first | exact measurableSet_Iic | exact measurableSet_Ioi

theorem cell_finite (u : ι → ℝ) (m : ι → Bool) : volume (cell u m) ≠ ⊤ := by
  have h : volume (cell u m) ≤ volume (Ioc (0:ℝ) 1) := measure_mono Set.inter_subset_left
  rw [Real.volume_Ioc] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem maskWeight_nonneg (u : ι → ℝ) (m : ι → Bool) : 0 ≤ maskWeight u m := ENNReal.toReal_nonneg

variable [Fintype ι] [DecidableEq ι]

theorem mask_sum (u : ι → ℝ) (P : (ι → Bool) → Prop) [DecidablePred P] :
    (∑ m : ι → Bool, if P m then maskWeight u m else 0) = (volume (Ioc (0:ℝ) 1 ∩ {t | P (mask u t)})).toReal := by
  classical
  rw [← Finset.sum_filter]
  unfold maskWeight
  rw [← ENNReal.toReal_sum (fun m _ => cell_finite u m)]
  have hd : (↑(Finset.univ.filter P) : Set (ι → Bool)).PairwiseDisjoint (cell u) := by
    intro m _ n _ hne
    change Disjoint (cell u m) (cell u n)
    rw [Set.disjoint_left]
    intro t ht hs
    exact hne (ht.2.symm.trans hs.2)
  rw [← measure_biUnion_finset hd (fun m _ => cell_measurable u m)]
  congr 2
  ext t
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, cell]
  constructor
  · rintro ⟨m,hm,ht,he⟩
    exact ⟨ht,he.symm ▸ hm⟩
  · rintro ⟨ht,hp⟩
    exact ⟨mask u t,hp,ht,rfl⟩

theorem mask_total (u : ι → ℝ) : ∑ m : ι → Bool, maskWeight u m = 1 := by
  classical
  have he := mask_sum u (fun _ => True)
  simpa [Real.volume_Ioc] using he

theorem mask_single (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (i : ι) :
    (∑ m : ι → Bool, if m i then maskWeight u m else 0) = u i := by
  classical
  rw [mask_sum u (fun m => m i = true)]
  have he : Ioc (0:ℝ) 1 ∩ {t | mask u t i = true} = Ioc 0 (u i) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, mask_true]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (hu i).2⟩,h.2⟩⟩
  rw [he, Real.volume_Ioc]
  simpa using ENNReal.toReal_ofReal (hu i).1

theorem mask_both (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (i j : ι) :
    (∑ m : ι → Bool, if m i && m j then maskWeight u m else 0) = min (u i) (u j) := by
  classical
  rw [mask_sum u (fun m => (m i && m j)=true)]
  have he : Ioc (0:ℝ) 1 ∩ {t | (mask u t i && mask u t j)=true} = Ioc 0 (min (u i) (u j)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Bool.and_eq_true, mask_true, le_min_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1.trans (hu i).2⟩,h.2⟩⟩
  rw [he,Real.volume_Ioc]
  simpa using ENNReal.toReal_ofReal (le_min (hu i).1 (hu j).1)

end Detection
