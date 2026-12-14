import MagicWord.Basic
import Mathlib.Data.List.FinRange

/-!
# Packing a list of relators into one relation

We start with a presentation on two generators. The extra letters are
`u,v` (a mitosis), `t` (translation) and `s` (dilation). The powers of the
dilation take the displacement 1 to *every* nonzero displacement modulo q.
This lets us impose commutation at all those displacements with four relations.
-/
namespace MagicWord.Embedding.Compression

variable {G H : Type} [Group G] [Group H]

/-- The sole relation depending on the contents of the input list. -/
def pack (R : List (F Two)) (a b t : G) : G :=
  ((List.finRange R.length).map (fun i => cj (ev a b (R.get i)) (t ^ i.val))).prod

theorem map_pack (f : G →* H) (R : List (F Two)) (a b t : G) :
    f (pack R a b t) = pack R (f a) (f b) (f t) := by
  simp [pack, map_list_prod, Function.comp_def, map_ev]

/-- There are sixteen fixed-form relations and one packed relation. -/
def constraints (R : List (F Two)) (q g : ℕ) (a b u v t s : G) : Prop :=
  t ^ q = 1 ∧ cj t s = t ^ g ∧
  Commute a s ∧ Commute b s ∧ Commute u s ∧ Commute v s ∧
  Commute (cj a t) u ∧ Commute (cj a t) v ∧
  Commute (cj b t) u ∧ Commute (cj b t) v ∧
  Commute a (cj a u) ∧ Commute a (cj b u) ∧
  Commute b (cj a u) ∧ Commute b (cj b u) ∧
  cj a v = a * cj a u ∧ cj b v = b * cj b u ∧ pack R a b t = 1

private def equations (R : List (F Two)) (q g : ℕ) (a b u v t s : G) : List G :=
  [t ^ q, cj t s * (t ^ g)⁻¹,
   br a s, br b s, br u s, br v s,
   br (cj a t) u, br (cj a t) v, br (cj b t) u, br (cj b t) v,
   br a (cj a u), br a (cj b u), br b (cj a u), br b (cj b u),
   cj a v * (a * cj a u)⁻¹, cj b v * (b * cj b u)⁻¹, pack R a b t]

/-- Alphabet in the order `a, b, u, v, t, s`. -/
abbrev Alphabet := Fin 6

def rels (R : List (F Two)) (q g : ℕ) : List (F Alphabet) :=
  equations R q g (FreeGroup.of 0) (FreeGroup.of 1) (FreeGroup.of 2)
    (FreeGroup.of 3) (FreeGroup.of 4) (FreeGroup.of 5)

@[simp] theorem length_rels (R : List (F Two)) (q g : ℕ) :
    (rels R q g).length = 17 := rfl

def word (i : Two) : F Alphabet := if i then FreeGroup.of 1 else FreeGroup.of 0

private lemma bracket (a b : G) : br a b = 1 ↔ Commute a b := by
  change a⁻¹ * b⁻¹ * a * b = 1 ↔ a * b = b * a
  rw [mul_assoc _ a b, ← mul_inv_rev, inv_mul_eq_one, eq_comm]

theorem satisfies (d : F Alphabet →* G) (R : List (F Two)) (q g : ℕ) :
    (∀ r ∈ rels R q g, d r = 1) ↔
      constraints R q g (d (FreeGroup.of 0)) (d (FreeGroup.of 1))
        (d (FreeGroup.of 2)) (d (FreeGroup.of 3))
        (d (FreeGroup.of 4)) (d (FreeGroup.of 5)) := by
  simp only [rels, equations, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, map_pack, map_br, map_cj, map_pow,
    map_inv, map_mul, mul_inv_eq_one, bracket, constraints]

private lemma commute_conj {a b : G} (h : Commute a b) (d : G) :
    Commute (cj a d) (cj b d) := by
  change d⁻¹ * a * d * (d⁻¹ * b * d) = d⁻¹ * b * d * (d⁻¹ * a * d)
  calc
    _ = d⁻¹ * (a * b) * d := by group
    _ = d⁻¹ * (b * a) * d := by rw [h.eq]
    _ = _ := by group

private lemma fixed {a b : G} (h : Commute a b) : cj a b = a := by
  rw [cj, mul_assoc, h.eq, inv_mul_cancel_left]

private lemma conj_mul (a b c : G) : cj (cj a b) c = cj a (b*c) := by
  unfold cj
  group

private lemma displace (a t s : G) (g : ℕ) (ht : cj t s = t^g)
    (ha : Commute a s) (k : ℕ) :
    cj (cj a (t^(g^k))) s = cj a (t^(g^(k+1))) := by
  have h : cj (t^(g^k)) s = (cj t s)^(g^k) := by
    simpa [cj] using (map_pow (MulAut.conj s⁻¹) t (g^k))
  rw [pow_succ', pow_mul, ← ht, ← h]
  calc
    _ = cj (cj a s) (cj (t^(g^k)) s) := by unfold cj; group
    _ = _ := by rw [fixed ha]

private lemma power_mod (t : G) (q n : ℕ) (ht : t^q = 1) :
    t^(n%q) = t^n := by
  simpa [pow_add, pow_mul, ht] using
    congrArg (fun d : ℕ => t^d) (Nat.mod_add_div n q)

/-- From one displaced commutator obtain all the off-diagonal ones. -/
private lemma off_diagonal {q g : ℕ}
    (cycle : ∀ i : ℕ, i < q → i ≠ 0 → ∃ k : ℕ, g^k % q = i)
    {a u t s : G} (htq : t^q = 1) (ht : cj t s = t^g)
    (ha : Commute a s) (hu : Commute u s) (hau : Commute (cj a t) u)
    {i j : ℕ} (hi : i < q) (hj : j < q) (hne : j ≠ i) :
    Commute (cj a (t^j)) (cj u (t^i)) := by
  have hd (k : ℕ) : Commute (cj a (t^(g^k))) u := by
    induction k with
    | zero => simpa using hau
    | succ k ih =>
      have h := commute_conj ih s
      rwa [displace a t s g ht ha k, fixed hu] at h
  obtain ⟨r, hr, hr0, he⟩ : ∃ r : ℕ, r < q ∧ r ≠ 0 ∧ t^r * t^i = t^j := by
    by_cases h : i < j
    · refine ⟨j-i, by omega, by omega, ?_⟩
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    · refine ⟨q+j-i, by omega, by omega, ?_⟩
      rw [← pow_add, Nat.sub_add_cancel (by omega), pow_add, htq, one_mul]
  obtain ⟨k, hk⟩ := cycle r hr hr0
  have h := commute_conj (hd k) (t^i)
  rwa [conj_mul, ← power_mod t q (g^k) htq, hk, he] at h

private lemma commute_eval {a b w : G} (ha : Commute a w) (hb : Commute b w)
    (r : F Two) : Commute (ev a b r) w := by
  induction r using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_left _
  | of i =>
    cases i
    · simpa [ev] using ha
    · simpa [ev] using hb
  | inv_of _ ih => rw [map_inv]; exact ih.inv_left
  | mul _ _ h k => rw [map_mul]; exact h.mul_left k

private lemma conj_eval (a b t : G) (r : F Two) :
    cj (ev a b r) t = ev (cj a t) (cj b t) r := by
  simpa [cj] using map_ev (MulAut.conj t⁻¹).toMonoidHom a b r

/-- All factors but one commute with `u`. If the product commutes as well, so does
the remaining factor. No commutation between the factors is required. -/
private lemma isolate {α : Type} (d : α → G) (u : G) (i : α)
    (hne : ∀ j, j ≠ i → Commute (d j) u) (l : List α)
    (hn : l.Nodup) (hi : i ∈ l) (hp : Commute (l.map d).prod u) :
    Commute (d i) u := by
  classical
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.prod_cons] at hp
    by_cases e : j = i
    · subst j
      have h : Commute (l.map d).prod u := by
        have hn' := hn.1
        clear hi hn ih hp
        induction l with
        | nil => simp
        | cons j l ih =>
          simp only [List.mem_cons, not_or] at hn'
          rw [List.map_cons, List.prod_cons]
          exact (hne j (Ne.symm hn'.1)).mul_left (ih hn'.2)
      simpa using hp.mul_left h.inv_left
    · exact ih hn.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
        (by simpa using (hne j e).inv_left.mul_left hp)

private theorem extract {q g : ℕ} {R : List (F Two)} (hq : R.length < q)
    (cycle : ∀ i : ℕ, i < q → i ≠ 0 → ∃ k : ℕ, g^k % q = i)
    {a b u t s : G} (htq : t^q = 1) (ht : cj t s = t^g)
    (ha : Commute a s) (hb : Commute b s) (hu : Commute u s)
    (hau : Commute (cj a t) u) (hbu : Commute (cj b t) u)
    (hp : pack R a b t = 1) (i : Fin R.length) : Commute (ev a b (R.get i)) u := by
  let d (j : Fin R.length) := cj (ev a b (R.get j)) (t^j.val)
  have hne (j : Fin R.length) (h : j ≠ i) : Commute (d j) (cj u (t^i.val)) := by
    have h₁ := lt_trans i.isLt hq
    have h₂ := lt_trans j.isLt hq
    have h₃ : j.val ≠ i.val := fun e => h (Fin.ext e)
    unfold d
    rw [conj_eval]
    exact commute_eval (off_diagonal cycle htq ht ha hu hau h₁ h₂ h₃)
      (off_diagonal cycle htq ht hb hu hbu h₁ h₂ h₃) _
  have h := isolate d _ i hne _ (List.nodup_finRange _) (List.mem_finRange i)
    (show Commute (pack R a b t) _ from hp.symm ▸ Commute.one_left _)
  have h' := commute_conj h (t^i.val)⁻¹
  simpa [d, conj_mul, show ∀ x : G, cj x 1 = x by simp [cj]] using h'

/-- The mitosis identity on generators extends to the whole subgroup. -/
private lemma diagonal {a b u v : G} (haa : Commute a (cj a u))
    (hab : Commute a (cj b u)) (hba : Commute b (cj a u)) (hbb : Commute b (cj b u))
    (ha : cj a v = a * cj a u) (hb : cj b v = b * cj b u) (r : F Two) :
    cj (ev a b r) v = ev a b r * cj (ev a b r) u := by
  have cross (i j : F Two) : Commute (ev a b i) (cj (ev a b j) u) := by
    rw [conj_eval]
    exact (commute_eval (commute_eval haa hba i).symm (commute_eval hab hbb i).symm j).symm
  have cmul (i j z : G) : cj (i*j) z = cj i z * cj j z := by unfold cj; group
  have cinv (i z : G) : cj i⁻¹ z = (cj i z)⁻¹ := by unfold cj; group
  induction r using FreeGroup.induction_on with
  | C1 => simp [cj]
  | of i =>
    cases i
    · simpa [ev] using ha
    · simpa [ev] using hb
  | inv_of i ih =>
    rw [map_inv, cinv, ih, (cross _ _).inv, cinv]
  | mul i j h k =>
    rw [map_mul, cmul, cmul, h, k]
    exact (cross j i).symm.mul_mul_mul_comm _ _

theorem forces {q g : ℕ} {R : List (F Two)} (hq : R.length < q)
    (cycle : ∀ i : ℕ, i < q → i ≠ 0 → ∃ k : ℕ, g^k % q = i)
    {a b u v t s : G} (h : constraints R q g a b u v t s) (r : F Two) (hr : r ∈ R) :
    ev a b r = 1 := by
  obtain ⟨htq,ht,ha,hb,hu,hv,hau,hav,hbu,hbv,haa,hab,hba,hbb,da,db,hp⟩ := h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
  have h₁ := extract hq cycle htq ht ha hb hu hau hbu hp i
  have h₂ := extract hq cycle htq ht ha hb hv hav hbv hp i
  have h := diagonal haa hab hba hbb da db (R.get i)
  rw [fixed h₁, fixed h₂] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

end MagicWord.Embedding.Compression
