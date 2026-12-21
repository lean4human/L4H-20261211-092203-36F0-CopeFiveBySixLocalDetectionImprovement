import OrbitData
import CertificateData

namespace Detection

theorem checkedLayer (k : Nat) (hk : k < 6) : checkLayer k = true := by
  interval_cases k
  · exact layer0
  · exact layer1
  · exact layer2
  · exact layer3
  · exact layer4
  · exact layer5

theorem extension (k : Nat) (hk : k < 6) (l : List (Fin 16)) (hl : l ∈ reps k) (a : Fin 16) :
    ∃ r ∈ reps (k+1), Orbit (a::l) r := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hl
  have hc := List.all_eq_true.mp (checkedLayer k hk) i.val (List.mem_range.mpr i.isLt)
  have ha := List.all_eq_true.mp hc a.val (List.mem_range.mpr a.isLt)
  let move := ((transitions k)[i.val]?.getD [])[a.val]?.getD ([],0)
  have ha' : (move.2 < (reps (k+1)).length) ∧
      sortColumns (applyMoves move.1 ((Fin.ofNat 16 a.val) :: (reps k)[i.val]?.getD [])) = (reps (k+1))[move.2]?.getD [] := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, move] using ha
  let r := (reps (k+1)).get ⟨move.2,ha'.1⟩
  have hr : r ∈ reps (k+1) := List.get_mem _ _
  have hi' : (reps k)[i.val]?.getD [] = l := by rw [List.getElem?_eq_getElem i.isLt]; exact hi
  have hr' : (reps (k+1))[move.2]?.getD [] = r := by rw [List.getElem?_eq_getElem ha'.1]; rfl
  have hfin : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have hsort : sortColumns (applyMoves move.1 (a::l)) = r := by simpa only [hfin,hi',hr'] using ha'.2
  refine ⟨r,hr,Orbit.trans (orbit_applyMoves move.1 (a::l)) (Orbit.perm ?_)⟩
  rw [← hsort]
  exact sortColumns_perm _

theorem cover (l : List (Fin 16)) (hl : l.length ≤ 6) : ∃ r ∈ reps l.length, Orbit l r := by
  induction l with
  | nil => exact ⟨[], by decide, orbit_refl _⟩
  | cons a l ih =>
    have hlt : l.length < 6 := by simp only [List.length_cons] at hl; omega
    obtain ⟨r,hr,horb⟩ := ih hlt.le
    obtain ⟨b,hb⟩ := orbit_cons horb a
    obtain ⟨s,hs,hbs⟩ := extension l.length hlt r hr b
    exact ⟨s, hs, Orbit.trans hb hbs⟩

end Detection
