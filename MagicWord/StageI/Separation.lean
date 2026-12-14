import MagicWord.StageI.Frame

/-!
# Separating the two factors of the clever word

Lemma 4.4, with the derived-subgroup hypothesis discharged for the concrete
construction. The last step of the lemma, the consequence of rotation
invariance, is used only at the end of the forcing argument.
-/

namespace MagicWord.StageI

variable {G : Type} [Group G] {R : List (F Two)} {W : F Two} {z : I → G} {v : G}

theorem conj_one_of_central {a : G} (h : ∀ u, Commute a u) : MulAut.conj a = 1 := by
  ext b
  change a * b * a⁻¹ = b
  rw [(h b).eq, mul_inv_cancel_right]

theorem modComm_of_br {a b : G} (h : MulAut.conj (br a b) = 1) : ModComm a b := by
  rw [map_br, br_eq_one] at h
  exact h

namespace Frame

theorem previousA (h : Frame R W z v) :
    A z = A (fun i => z (i-1)) * v^2 := by
  have hi := h.reflect.value
  have ha : A (iota z) = (A (fun i => z (i-1)))⁻¹ := by
    simp [A, iota, br, mul_assoc]
  rw [ha, D_iota] at hi
  have prev := eq_mul_of_mul_inv_eq hi
  rw [eq_mul_inv_of_mul_eq h.value, ← inv_inv (A (fun i => z (i-1))), prev,
    mul_inv_rev, (h.central (D R W z)⁻¹).eq]
  group

theorem nextD (h : Frame R W z v) :
    D R W (fun i => z (i+1)) = D R W z * (v^2)⁻¹ := by
  have h1 := (h.tau 1).previousA
  simp only [sub_add_cancel] at h1
  rw [eq_inv_mul_of_mul_eq (h.tau 1).value, h1, mul_inv_rev,
    mul_assoc, ← eq_inv_mul_of_mul_eq h.value]
  exact ((h.central _).pow_left 2).inv_left.eq

theorem iterateD (h : Frame R W z v) (n : ℕ) :
    D R W (fun i => z (i+n)) = D R W z * ((v^2)⁻¹)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := (h.tau n).nextD
    rw [ih] at hn
    simpa only [Nat.cast_succ, add_assoc, add_comm (1:I), pow_succ, mul_assoc] using hn

theorem comm_N (h : Frame R W z v) (n : ℕ) : br (N z (g^n)) (z 0) = v^2 := by
  have aux {u : I → G} (hu : Frame R W u v) : br (N u 1) (u 0) = v^2 := by
    calc
      _ = u (-1) * (u 0)⁻¹ * A u * ((u (-1))⁻¹ * u 0) := by unfold N A br; group
      _ = v^2 := by
        rw [hu.previousA, mul_assoc (_ * _) _ _, mul_assoc _ _ ((u (-1))⁻¹ * u 0),
          ((hu.central _).pow_left 2).eq]
        simp only [A, br, sub_self, zero_sub]
        group
  simpa only [N, mul_one, mul_zero, mul_neg] using aux (h.sigma n)

theorem comm_D_zero (h : Frame R W z v) : Commute (D R W z) (z 0) := by
  let H := Subgroup.closure (Set.range fun n : ℕ => N z (g ^ n))
  have hm (u : G) (hu : u ∈ H) : ModComm u (z 0) := by
    refine closure_mod (s := Set.range fun n : ℕ => N z (g ^ n)) ?_ hu
    rintro _ ⟨n, rfl⟩
    apply modComm_of_br
    rw [h.comm_N, map_pow, conj_one_of_central h.central, one_pow]
  have hn (n : ℕ) : N z (g ^ n) ∈ H := Subgroup.subset_closure ⟨n,rfl⟩
  have hn' (n : ℕ) : N z (488 * g^n) ∈ H := by
    obtain ⟨k,hk⟩ := step_pow
    rw [hk, ← pow_add]
    exact hn _
  apply comm_der hm
  refine (der H).mul_mem (Dplus_mem _ _ _ _ ?_) ((der H).inv_mem (Dplus_mem _ _ _ _ ?_))
  · exact fun _ hp n => ev_der (hn n) (hn' n) (der_le _ hp)
  · intro P hp n
    rw [atPair, N_iota, N_iota]
    exact ev_der (H.inv_mem (hn n)) (H.inv_mem (hn' n)) (der_le _ hp)

theorem central_D (h : Frame R W z v) (a : G) : Commute (D R W z) a := by
  refine span_comm h.span ?_ a
  intro i
  have hi := (h.tau i.val).comm_D_zero
  rw [h.iterateD, zero_add, ZMod.natCast_zmod_val] at hi
  have hc := (((h.central (z i)).pow_left 2).inv_left.pow_left i.val).inv_left
  simpa only [mul_inv_cancel_right] using hi.mul_left hc

theorem central_A (h : Frame R W z v) (a : G) : Commute (A z) a := by
  rw [eq_mul_inv_of_mul_eq h.value]
  exact (h.central a).mul_left (h.central_D a).inv_left

theorem separate (h : Frame R W z v) {i j : I} (hij : bar i ≠ bar j) :
    ModComm (z i) (z j) := by
  have aux (k l : I) (n : ℕ) (e : k - l = g^n) : ModComm (z k) (z l) := by
    have ht := conj_one_of_central ((h.tau l).sigma n).central_A
    simp only [A, mul_one, mul_zero, zero_add, ← e, sub_add_cancel] at ht
    have hc := modComm_of_br ht
    rw [ModComm, map_inv] at hc
    simpa using hc.inv_left
  rcases unit_pow (i-j) (by rw [map_sub]; exact sub_ne_zero.mpr hij) with
    ⟨n,hn⟩ | ⟨n,hn⟩
  · exact aux i j n hn
  · rw [neg_sub] at hn
    exact (aux j i n hn).symm

end Frame
end MagicWord.StageI
