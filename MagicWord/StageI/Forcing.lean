import MagicWord.StageI.Recover
import MagicWord.StageI.Rotation

/-! # Both conclusions of Lemma 4.8 -/

namespace MagicWord.StageI.Frame

variable {G : Type} [Group G] {R : List (F Two)} {W : F Two} {z : I → G} {v : G}

theorem isolated (h : Frame R W z v) (hr : R.length ≤ 26) : Isolated R z :=
  fun _ hp => h.isolate hr hp

theorem forced (h : Frame R W z v) (hr : R.length ≤ 26)
    (r : F Two) (hrm : r ∈ R) (P : F Two) :
    Commute (ev (K z 0) (K z 1) r) (ev (K z 0) (K z 1) P) :=
  (h.isolated hr).forced r hrm P

theorem vanishes (h : Frame R W z v) (hr : R.length ≤ 26) (hw : proj R W = 1) :
    v = 1 :=
  h.conclude fun t ht => by
    have hi : Isolated R (fun i => (t i)⁻¹) := by
      intro P hp
      simpa only [inv_inv] using (ht.isolate hr hp).symm
    exact ⟨(ht.isolated hr).star_one hw, by simpa only [inv_inv] using hi.star_one hw⟩

end MagicWord.StageI.Frame
