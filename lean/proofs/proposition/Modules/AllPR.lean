import CertificateLocal
import PhysicalOrbit
import CertificateData

namespace Detection

def certList : List Certificate := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95, c96, c97, c98, c99, c100]

def certCols (c : Certificate) : List (Fin 16) := c.cols.map (Fin.ofNat 16)

theorem certList_valid : certList.all valid = true := by
  simp only [certList, List.all_cons, List.all_nil, c0_valid, c1_valid, c2_valid, c3_valid, c4_valid, c5_valid, c6_valid, c7_valid, c8_valid, c9_valid, c10_valid, c11_valid, c12_valid, c13_valid, c14_valid, c15_valid, c16_valid, c17_valid, c18_valid, c19_valid, c20_valid, c21_valid, c22_valid, c23_valid, c24_valid, c25_valid, c26_valid, c27_valid, c28_valid, c29_valid, c30_valid, c31_valid, c32_valid, c33_valid, c34_valid, c35_valid, c36_valid, c37_valid, c38_valid, c39_valid, c40_valid, c41_valid, c42_valid, c43_valid, c44_valid, c45_valid, c46_valid, c47_valid, c48_valid, c49_valid, c50_valid, c51_valid, c52_valid, c53_valid, c54_valid, c55_valid, c56_valid, c57_valid, c58_valid, c59_valid, c60_valid, c61_valid, c62_valid, c63_valid, c64_valid, c65_valid, c66_valid, c67_valid, c68_valid, c69_valid, c70_valid, c71_valid, c72_valid, c73_valid, c74_valid, c75_valid, c76_valid, c77_valid, c78_valid, c79_valid, c80_valid, c81_valid, c82_valid, c83_valid, c84_valid, c85_valid, c86_valid, c87_valid, c88_valid, c89_valid, c90_valid, c91_valid, c92_valid, c93_valid, c94_valid, c95_valid, c96_valid, c97_valid, c98_valid, c99_valid, c100_valid, Bool.and_self]

theorem certList_reps : certList.map certCols = reps 6 := by decide

theorem certPattern_eq (c : Certificate) (hc : valid c = true) : listPattern (certCols c) = certPattern c := by
  have hlen : c.cols.length = 6 := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    tauto
  have hcols : c.cols.all (· < 16) = true := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    tauto
  funext x y
  have hy : y.val < c.cols.length := by omega
  have hv : c.cols[y.val] < 16 := by
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hcols _ (List.getElem_mem hy))
  unfold listPattern certCols certPattern entry columnBit
  rw [List.getElem?_map,List.getElem?_eq_getElem hy]
  simp [Fin.ofNat, Nat.mod_eq_of_lt hv]

theorem local_rep (l : List (Fin 16)) (hl : l ∈ reps 6) : isLocal (lossy (13/30) (pr (listPattern l))) := by
  rw [← certList_reps] at hl
  obtain ⟨c,hc,hlc⟩ := List.mem_map.mp hl
  have hv := List.all_eq_true.mp certList_valid c hc
  rw [← hlc,certPattern_eq c hv]
  exact local_certificate c hv

theorem local_columns (l : List (Fin 16)) (hl : l.length = 6) : isLocal (lossy (13/30) (pr (listPattern l))) := by
  obtain ⟨r,hr,horb⟩ := cover l (by omega)
  rw [hl] at hr
  exact local_orbit horb hl (local_rep r hr)

theorem code_column : ∀ (v : Fin 5 → Bool), ∃ c : Fin 16, ∀ x, columnBit c x = (v x != v 0) := by decide

theorem allPR (f : Pattern) : isLocal (lossy (13/30) (pr f)) := by
  choose c hc using fun y : Fin 6 => code_column (fun x => f x y)
  let l := List.ofFn c
  have hl : l.length=6 := by simp [l]
  have hp : f = relabel (listPattern l) id id (fun _ => false) (fun y => f 0 y) := by
    funext x y
    unfold relabel listPattern
    simp only [l, List.getElem?_ofFn, dite_eq_left y.isLt, Option.getD_some, id_eq, Bool.bne_false]
    rw [hc y x]
    cases a : f x y <;> cases b : f 0 y <;> rfl
  rw [hp]
  exact local_relabel _ _ _ _ _ (local_columns l hl)

end Detection
