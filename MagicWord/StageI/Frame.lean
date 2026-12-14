import MagicWord.Universal
import MagicWord.StageI.Deep

/-!
# The symmetries of the first parser

A frame is a generating family satisfying the parser relations with fixed
value $v$. Changing the frame avoids the need to construct automorphisms of
the quotient group explicitly.
-/

namespace MagicWord.StageI

variable {G : Type} [Group G] {R : List (F Two)} {W : F Two} {z : I → G} {v : G}

structure Frame (R : List (F Two)) (W : F Two) (z : I → G) (v : G) : Prop where
  span : Subgroup.closure (Set.range z) = ⊤
  central : ∀ u, Commute v u
  pow : v ^ p = 1
  fixed : ∀ f, Gamma f → FreeGroup.lift z (f (W1 R W)) = v

theorem span_comm {u : G} (span : Subgroup.closure (Set.range z) = ⊤)
    (h : ∀ i, Commute u (z i)) (a : G) : Commute u a := by
  have hle : Subgroup.closure (Set.range z) ≤ Subgroup.centralizer {u} := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h i).symm.eq
  rw [span] at hle
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top a))).symm

theorem canonical (R : List (F Two)) (W : F Two) :
    Frame R W (q1 (W1 R W) ∘ FreeGroup.of) (q1 (W1 R W) (W1 R W)) := by
  let q := q1 (W1 R W)
  let L := Subgroup.closure (Set.range (q ∘ FreeGroup.of))
  have hs : L = ⊤ := by
    apply top_unique
    intro u hu_top; clear hu_top
    obtain ⟨w,rfl⟩ := q1_surjective (W1 R W) u
    change q w ∈ L
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact L.one_mem
    | of i => exact Subgroup.subset_closure ⟨i,rfl⟩
    | inv_of i ih => rw [map_inv]; exact L.inv_mem ih
    | mul a b ha hb => rw [map_mul]; exact L.mul_mem ha hb
  have h := rel1_q1 (W1 R W)
  refine ⟨hs, span_comm hs ?_, ?_, ?_⟩
  · simpa only [lift_self] using h.central
  · simpa only [lift_self] using h.pow
  · simpa only [lift_self] using h.fixed

namespace Frame

theorem value (h : Frame R W z v) : A z * D R W z = v := by
  simpa only [lift_W1, MonoidHom.id_apply] using h.fixed _ .id

private theorem reindex (h : Frame R W z v) (f : I → I) (hf : Function.Surjective f)
    (t : F I →* F I) (ht : Gamma t) (he : FreeGroup.lift (z ∘ f) = (FreeGroup.lift z).comp t) :
    Frame R W (z ∘ f) v := by
  refine ⟨by rw [hf.range_comp, h.span], h.central, h.pow, ?_⟩
  intro u hu
  rw [he]
  exact h.fixed _ (Gamma.comp ht hu)

theorem tau (h : Frame R W z v) (a : I) : Frame R W (fun i => z (i+a)) v := by
  let n := a.val
  have aux (m : ℕ) : Frame R W (fun i => z (i + m)) v := by
    induction m with
    | zero => simpa
    | succ m ih =>
      have hs := ih.reindex (fun i => i+1) (fun i => ⟨i-1, sub_add_cancel i 1⟩)
        shift (.shift .id) (by ext; simp [shift])
      simpa only [Nat.cast_succ, Function.comp_def, add_assoc, add_comm (1:I)] using hs
  simpa [n] using aux n

theorem sigma (h : Frame R W z v) (n : ℕ) :
    Frame R W (fun i => z (g^n * i)) v := by
  induction n with
  | zero => simpa
  | succ m ih =>
    have hs := ih.reindex (fun i => g*i)
      (fun i => ⟨2*i, by dsimp; rw [← mul_assoc, g_two, one_mul]⟩)
      scale (.scale .id) (by ext; simp [scale])
    simpa only [pow_succ, Function.comp_def, mul_assoc] using hs

theorem reflect (h : Frame R W z v) : Frame R W (iota z) v := by
  refine ⟨?_, h.central, h.pow, ?_⟩
  · apply top_unique
    rw [← h.span]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure ⟨-i, by simp [iota]⟩)
  · intro u hu
    have he : FreeGroup.lift (iota z) = (FreeGroup.lift z).comp flip := by
      ext; simp [flip, iota]
    rw [he]
    exact h.fixed _ (Gamma.comp (.flip .id) hu)

end Frame

end MagicWord.StageI
