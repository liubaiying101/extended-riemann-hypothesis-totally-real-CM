module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.TypeStar

/-!
# Abstract algebraic Hida projector `hidaProjector`

Constructs Hida's ordinary idempotent projector `e = lim_{n → ∞} U^{n!}` purely algebraically via
`IsAdicComplete.lift` on finite quotients `M ⧸ (I ^ r • ⊤)`:
* `finIdempotent`, `finInvOnRange`: finite-module idempotent power `f ^ (|End(Q)|!)` and its
  pseudo-inverse `f ^ ((|End(Q)| + 1)! - 1)`.
* `hidaProjector`: inverse-limit lift `M →ₗ[R] M` on any `I`-adically complete `R`-module `M`
  whose quotients `M ⧸ (I ^ r • ⊤)` are finite.
* `hidaProjector_idempotent`, `hidaProjector_comm`, `hidaProjector_U_bijective`,
  `hidaProjector_map`, `hidaProjector_semilinear_map`, `hidaProjector_mul_comm`,
  `hidaProjector_of_eigenvalue_isUnit`, `hidaProjector_of_eigenvalue_mem`.
-/

@[expose] public section

noncomputable section

open Submodule

namespace Lib.HilbertModularForms

/-! ### Finite-module idempotent `f ^ (|End(Q)|!)` -/

/-- On a finite `R`-module `Q`, the stable idempotent power `f ^ (|End_R(Q)|!)`. -/
def finIdempotent {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    (f : Module.End R Q) : Module.End R Q :=
  f ^ (Nat.card (Module.End R Q)).factorial

/-- On a finite `R`-module `Q`, the pseudo-inverse power `f ^ ((|End_R(Q)| + 1)! - 1)` inverting
`f` on `range (finIdempotent f)`. -/
def finInvOnRange {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    (f : Module.End R Q) : Module.End R Q :=
  f ^ ((Nat.card (Module.End R Q) + 1).factorial - 1)

theorem finite_moduleEnd {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] [Finite Q] :
    Finite (Module.End R Q) :=
  Finite.of_injective (fun f : Module.End R Q ↦ (f : Q → Q)) DFunLike.coe_injective

private theorem pow_add_mul_eq {M : Type*} [Monoid M] {f : M} {a b : ℕ}
    (h : f ^ (a + b) = f ^ a) : ∀ {t : ℕ} (m : ℕ), a ≤ t → f ^ (t + m * b) = f ^ t
  | _, 0, _ => by simp
  | t, m + 1, ht => by
    rw [Nat.add_one_mul, ← add_assoc, pow_add, show t + m * b = (t - a + m * b) + a by omega,
      pow_add, mul_assoc, ← pow_add, h, ← pow_add,
      show t - a + m * b + a = t + m * b by omega]
    exact pow_add_mul_eq h m ht

private theorem exists_pow_period {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    [Finite Q] (f : Module.End R Q) :
    ∃ a b : ℕ, 1 ≤ b ∧ a ≤ Nat.card (Module.End R Q) ∧ b ≤ Nat.card (Module.End R Q) ∧
      f ^ (a + b) = f ^ a := by
  have : Finite (Module.End R Q) := finite_moduleEnd
  let : Fintype (Module.End R Q) := Fintype.ofFinite _
  set k := Nat.card (Module.End R Q)
  have hlt : Fintype.card (Module.End R Q) < Fintype.card (Fin (k + 1)) := by
    simp [k, Nat.card_eq_fintype_card]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (k + 1) ↦ f ^ i.1) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact ⟨i.1, j.1 - i.1, by omega, by omega, by omega, by rw [Nat.add_sub_of_le h.le]; exact hfeq.symm⟩
  · exact ⟨j.1, i.1 - j.1, by omega, by omega, by omega, by rw [Nat.add_sub_of_le h.le]; exact hfeq⟩

theorem finIdempotent_eq_pow_factorial {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    [Finite Q] (f : Module.End R Q) {n : ℕ} (hn : Nat.card (Module.End R Q) ≤ n) :
    f ^ n.factorial = finIdempotent f := by
  obtain ⟨a, b, hb1, ha, hb, hper⟩ := exists_pow_period f
  set k := Nat.card (Module.End R Q)
  have hk_dvd : b ∣ k.factorial := Nat.dvd_factorial (by omega) hb
  have hn_dvd : b ∣ n.factorial := Nat.dvd_factorial (by omega) (hb.trans hn)
  have hle : k.factorial ≤ n.factorial := Nat.factorial_le hn
  obtain ⟨q, hq⟩ := Nat.dvd_sub hn_dvd hk_dvd
  rw [mul_comm] at hq
  rw [finIdempotent, show n.factorial = k.factorial + q * b by omega]
  exact pow_add_mul_eq hper q (ha.trans (Nat.self_le_factorial k))

theorem finIdempotent_idempotent {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    [Finite Q] (f : Module.End R Q) :
    finIdempotent f * finIdempotent f = finIdempotent f := by
  obtain ⟨a, b, hb1, ha, hb, hper⟩ := exists_pow_period f
  set k := Nat.card (Module.End R Q)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (by omega : 0 < b) hb
  rw [finIdempotent, ← pow_add, show k.factorial + k.factorial = k.factorial + q * b by
    rw [hq, mul_comm]]
  exact pow_add_mul_eq hper q (ha.trans (Nat.self_le_factorial k))

theorem finInvOnRange_eq_pow_factorial_sub_one {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] [Finite Q] (f : Module.End R Q) {n : ℕ}
    (hn : Nat.card (Module.End R Q) + 1 ≤ n) :
    f ^ (n.factorial - 1) = finInvOnRange f := by
  obtain ⟨a, b, hb1, ha, hb, hper⟩ := exists_pow_period f
  set k := Nat.card (Module.End R Q)
  have hk1_dvd : b ∣ (k + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hn_dvd : b ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hle : (k + 1).factorial ≤ n.factorial := Nat.factorial_le hn
  have hpos1 : 1 ≤ (k + 1).factorial := Nat.factorial_pos _
  obtain ⟨q, hq⟩ := Nat.dvd_sub hn_dvd hk1_dvd
  rw [mul_comm] at hq
  have h1 : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial (k + 1)
  rw [finInvOnRange, show n.factorial - 1 = ((k + 1).factorial - 1) + q * b by omega]
  exact pow_add_mul_eq hper q (by omega)

theorem mul_finInvOnRange {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] [Finite Q]
    (f : Module.End R Q) : f * finInvOnRange f = finIdempotent f := by
  rw [finInvOnRange, ← pow_succ', Nat.sub_add_cancel (Nat.factorial_pos _)]
  exact finIdempotent_eq_pow_factorial f (Nat.le_succ _)

theorem finInvOnRange_mul {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] [Finite Q]
    (f : Module.End R Q) : finInvOnRange f * f = finIdempotent f := by
  rw [finInvOnRange, ← pow_succ, Nat.sub_add_cancel (Nat.factorial_pos _)]
  exact finIdempotent_eq_pow_factorial f (Nat.le_succ _)

theorem finIdempotent_mul_finInvOnRange {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    [Finite Q] (f : Module.End R Q) : finIdempotent f * finInvOnRange f = finInvOnRange f := by
  obtain ⟨a, b, hb1, ha, hb, hper⟩ := exists_pow_period f
  set k := Nat.card (Module.End R Q)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (by omega : 0 < b) hb
  have h1 : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial (k + 1)
  rw [finIdempotent, finInvOnRange, ← pow_add,
    show k.factorial + ((k + 1).factorial - 1) = ((k + 1).factorial - 1) + q * b by
      rw [hq, mul_comm, add_comm]]
  exact pow_add_mul_eq hper q (by omega)

/-! ### Abstract algebraic Hida projector on `I`-adically complete modules -/

/-- Induced endomorphism of `M ⧸ (I ^ r • ⊤)` from `U : Module.End R M`. -/
def modPowEnd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (U : Module.End R M) (r : ℕ) :
    Module.End R (M ⧸ (I ^ r • ⊤ : Submodule R M)) :=
  Submodule.mapQ (I ^ r • ⊤) (I ^ r • ⊤) U fun _ hx ↦
    Submodule.smul_induction_on hx
      (fun a ha m _ ↦ Submodule.mem_comap.mpr (by rw [map_smul]; exact Submodule.smul_mem_smul ha trivial))
      (fun _ _ hx hy ↦ Submodule.mem_comap.mpr (by rw [map_add]; exact Submodule.add_mem _ hx hy))

theorem modPowEnd_mkQ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (U : Module.End R M) (r : ℕ) :
    modPowEnd I U r ∘ₗ (I ^ r • ⊤ : Submodule R M).mkQ =
      (I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ U := by
  ext m; rfl

theorem modPowEnd_pow_mkQ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (U : Module.End R M) (r : ℕ) :
    ∀ n : ℕ, ((modPowEnd I U r) ^ n) ∘ₗ (I ^ r • ⊤ : Submodule R M).mkQ =
      (I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ (U ^ n)
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      modPowEnd_mkQ, ← LinearMap.comp_assoc, modPowEnd_pow_mkQ I U r n, LinearMap.comp_assoc]

private theorem factorPow_comp_modPowEnd_pow {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) (U : Module.End R M) {r s : ℕ} (hle : r ≤ s) (n : ℕ) :
    Submodule.factorPow I M hle ∘ₗ (((modPowEnd I U s) ^ n) ∘ₗ (I ^ s • ⊤ : Submodule R M).mkQ) =
      ((modPowEnd I U r) ^ n) ∘ₗ (I ^ r • ⊤ : Submodule R M).mkQ := by
  rw [modPowEnd_pow_mkQ, ← LinearMap.comp_assoc, show Submodule.factorPow I M hle ∘ₗ
      (I ^ s • ⊤ : Submodule R M).mkQ = (I ^ r • ⊤ : Submodule R M).mkQ by ext m; rfl,
    ← modPowEnd_pow_mkQ]

theorem factorPow_comp_finIdempotent {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (U : Module.End R M) {r s : ℕ} (hle : r ≤ s) :
    Submodule.factorPow I M hle ∘ₗ
        (finIdempotent (modPowEnd I U s) ∘ₗ (I ^ s • ⊤ : Submodule R M).mkQ) =
      finIdempotent (modPowEnd I U r) ∘ₗ (I ^ r • ⊤ : Submodule R M).mkQ := by
  have := hfin r; have := hfin s
  set N := max (Nat.card (Module.End R (M ⧸ (I ^ r • ⊤ : Submodule R M))))
    (Nat.card (Module.End R (M ⧸ (I ^ s • ⊤ : Submodule R M))))
  rw [← finIdempotent_eq_pow_factorial (modPowEnd I U s) (le_max_right _ _),
    ← finIdempotent_eq_pow_factorial (modPowEnd I U r) (le_max_left _ _)]
  exact factorPow_comp_modPowEnd_pow I U hle N.factorial

/-- **Hida's ordinary projector** `e = lim_{n → ∞} U^{n!}` on an `I`-adically complete `R`-module
`M` with finite quotients `M ⧸ (I ^ r • ⊤)`, built cleanly via `IsAdicComplete.lift`. -/
def hidaProjector {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I M]
    (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (U : Module.End R M) : Module.End R M :=
  IsAdicComplete.lift I
    (fun r ↦ finIdempotent (modPowEnd I U r) ∘ₗ (I ^ r • ⊤ : Submodule R M).mkQ)
    (fun hle ↦ factorPow_comp_finIdempotent I hfin U hle)

theorem hidaProjector_mkQ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I M]
    (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (U : Module.End R M) (r : ℕ) :
    (I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ hidaProjector I hfin U =
      finIdempotent (modPowEnd I U r) ∘ₗ (I ^ r • ⊤ : Submodule R M).mkQ :=
  IsAdicComplete.mkQ_comp_lift _ _ r

theorem hidaProjector_idempotent {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I M]
    (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (U : Module.End R M) :
    hidaProjector I hfin U * hidaProjector I hfin U = hidaProjector I hfin U := by
  apply DFunLike.coe_injective; refine IsHausdorff.funext I fun r m ↦ ?_; have := hfin r
  change ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ (hidaProjector I hfin U ∘ₗ hidaProjector I hfin U)) m =
    ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ hidaProjector I hfin U) m
  rw [← LinearMap.comp_assoc, hidaProjector_mkQ, LinearMap.comp_assoc, hidaProjector_mkQ,
    ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, finIdempotent_idempotent]

theorem hidaProjector_apply_self {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I M]
    (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (U : Module.End R M) (m : M) :
    hidaProjector I hfin U (hidaProjector I hfin U m) = hidaProjector I hfin U m :=
  LinearMap.congr_fun (hidaProjector_idempotent I hfin U) m

/-- Semilinear functoriality of `hidaProjector` along any `σ : R →+* S` with `I.map σ ≤ J`. -/
theorem hidaProjector_semilinear_map {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {I : Ideal R} {J : Ideal S} [IsAdicComplete I M] [IsAdicComplete J N]
    (hfinM : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (hfinN : ∀ r : ℕ, Finite (N ⧸ (J ^ r • ⊤ : Submodule S N)))
    {σ : R →+* S} (hIJ : I.map σ ≤ J) {U : Module.End R M} {V : Module.End S N}
    (φ : M →ₛₗ[σ] N) (hφ : φ ∘ₛₗ U = V ∘ₛₗ φ) :
    φ ∘ₛₗ hidaProjector I hfinM U = hidaProjector J hfinN V ∘ₛₗ φ := by
  have hpow : ∀ n : ℕ, φ ∘ₛₗ (U ^ n) = (V ^ n) ∘ₛₗ φ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hφ, ← LinearMap.comp_assoc]
  have hmem : ∀ (r : ℕ) (x : M), x ∈ (I ^ r • ⊤ : Submodule R M) →
      φ x ∈ (J ^ r • ⊤ : Submodule S N) := by
    intro r x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha m _
      rw [map_smulₛₗ]
      exact Submodule.smul_mem_smul
        ((Ideal.pow_right_mono hIJ r) (Ideal.map_pow σ I r ▸ Ideal.mem_map_of_mem σ ha)) trivial
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  apply DFunLike.coe_injective; refine IsHausdorff.funext J fun r m ↦ ?_
  have := hfinM r; have := hfinN r
  set K := max (Nat.card (Module.End R (M ⧸ (I ^ r • ⊤ : Submodule R M))))
    (Nat.card (Module.End S (N ⧸ (J ^ r • ⊤ : Submodule S N))))
  have hM : (I ^ r • ⊤ : Submodule R M).mkQ (hidaProjector I hfinM U m) =
      (I ^ r • ⊤ : Submodule R M).mkQ ((U ^ K.factorial) m) := by
    have h1 := LinearMap.congr_fun (hidaProjector_mkQ I hfinM U r) m
    rw [← finIdempotent_eq_pow_factorial (modPowEnd I U r) (le_max_left _ _)] at h1
    exact h1.trans (LinearMap.congr_fun (modPowEnd_pow_mkQ I U r K.factorial) m)
  have hN : (J ^ r • ⊤ : Submodule S N).mkQ (hidaProjector J hfinN V (φ m)) =
      (J ^ r • ⊤ : Submodule S N).mkQ ((V ^ K.factorial) (φ m)) := by
    have h1 := LinearMap.congr_fun (hidaProjector_mkQ J hfinN V r) (φ m)
    rw [← finIdempotent_eq_pow_factorial (modPowEnd J V r) (le_max_right _ _)] at h1
    exact h1.trans (LinearMap.congr_fun (modPowEnd_pow_mkQ J V r K.factorial) (φ m))
  have hsub : hidaProjector I hfinM U m - (U ^ K.factorial) m ∈ (I ^ r • ⊤ : Submodule R M) := by
    rwa [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
  change (J ^ r • ⊤ : Submodule S N).mkQ (φ (hidaProjector I hfinM U m)) =
    (J ^ r • ⊤ : Submodule S N).mkQ (hidaProjector J hfinN V (φ m))
  rw [hN, ← LinearMap.comp_apply (f := V ^ K.factorial), ← hpow K.factorial, LinearMap.comp_apply,
    ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← map_sub]
  exact hmem r _ hsub

theorem hidaProjector_map {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) [IsAdicComplete I M] [IsAdicComplete I N]
    (hfinM : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (hfinN : ∀ r : ℕ, Finite (N ⧸ (I ^ r • ⊤ : Submodule R N)))
    {U : Module.End R M} {V : Module.End R N} (φ : M →ₗ[R] N) (hφ : φ ∘ₗ U = V ∘ₗ φ) :
    φ ∘ₗ hidaProjector I hfinM U = hidaProjector I hfinN V ∘ₗ φ :=
  hidaProjector_semilinear_map hfinM hfinN (by simp) φ hφ

theorem hidaProjector_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I M] (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    {T U : Module.End R M} (hTU : Commute T U) : Commute T (hidaProjector I hfin U) :=
  hidaProjector_map I hfin hfin T hTU

/-- `U` restricts to a bijection on `range (hidaProjector I hfin U)`. -/
theorem hidaProjector_U_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I M] (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (U : Module.End R M) :
    Function.Bijective (LinearMap.restrict U (p := LinearMap.range (hidaProjector I hfin U))
      (q := LinearMap.range (hidaProjector I hfin U)) (fun _ ⟨y, hy⟩ ↦
        ⟨U y, hy ▸ (LinearMap.congr_fun (hidaProjector_comm I hfin (Commute.refl U)) y).symm⟩)) := by
  have hcomp : ∀ {r s : ℕ} (hle : r ≤ s), Submodule.factorPow I M hle ∘ₗ
      (finInvOnRange (modPowEnd I U s) ∘ₗ (I ^ s • ⊤ : Submodule R M).mkQ) =
      finInvOnRange (modPowEnd I U r) ∘ₗ (I ^ r • ⊤ : Submodule R M).mkQ := fun {r s} hle ↦ by
    have := hfin r; have := hfin s
    set N := max (Nat.card (Module.End R (M ⧸ (I ^ r • ⊤ : Submodule R M))) + 1)
      (Nat.card (Module.End R (M ⧸ (I ^ s • ⊤ : Submodule R M))) + 1)
    rw [← finInvOnRange_eq_pow_factorial_sub_one (modPowEnd I U s) (le_max_right _ _),
      ← finInvOnRange_eq_pow_factorial_sub_one (modPowEnd I U r) (le_max_left _ _)]
    exact factorPow_comp_modPowEnd_pow I U hle (N.factorial - 1)
  let V : Module.End R M := IsAdicComplete.lift I
    (fun r ↦ finInvOnRange (modPowEnd I U r) ∘ₗ (I ^ r • ⊤ : Submodule R M).mkQ) hcomp
  have hUV : U * V = hidaProjector I hfin U := by
    apply DFunLike.coe_injective; refine IsHausdorff.funext I fun r m ↦ ?_; have := hfin r
    change ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ (U ∘ₗ V)) m =
      ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ hidaProjector I hfin U) m
    rw [← LinearMap.comp_assoc, ← modPowEnd_mkQ, LinearMap.comp_assoc, IsAdicComplete.mkQ_comp_lift,
      ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, mul_finInvOnRange, hidaProjector_mkQ]
  have hVU : V * U = hidaProjector I hfin U := by
    apply DFunLike.coe_injective; refine IsHausdorff.funext I fun r m ↦ ?_; have := hfin r
    change ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ (V ∘ₗ U)) m =
      ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ hidaProjector I hfin U) m
    rw [← LinearMap.comp_assoc, IsAdicComplete.mkQ_comp_lift, LinearMap.comp_assoc, ← modPowEnd_mkQ,
      ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, finInvOnRange_mul, hidaProjector_mkQ]
  have hVe : hidaProjector I hfin U * V = V := by
    apply DFunLike.coe_injective; refine IsHausdorff.funext I fun r m ↦ ?_; have := hfin r
    change ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ (hidaProjector I hfin U ∘ₗ V)) m =
      ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ V) m
    rw [← LinearMap.comp_assoc, hidaProjector_mkQ, LinearMap.comp_assoc, IsAdicComplete.mkQ_comp_lift,
      ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, finIdempotent_mul_finInvOnRange]
  refine ⟨fun ⟨_, hx₁⟩ ⟨_, hx₂⟩ h ↦ Subtype.ext ?_, fun ⟨_, hy⟩ ↦ ?_⟩
  · rcases hx₁ with ⟨a₁, rfl⟩; rcases hx₂ with ⟨a₂, rfl⟩
    have hV : (V * U) (hidaProjector I hfin U a₁) = (V * U) (hidaProjector I hfin U a₂) :=
      congrArg V (congrArg Subtype.val h)
    simpa [hVU, hidaProjector_apply_self] using hV
  · rcases hy with ⟨a, rfl⟩
    refine ⟨⟨V (hidaProjector I hfin U a), ⟨V (hidaProjector I hfin U a),
      LinearMap.congr_fun hVe _⟩⟩, Subtype.ext ?_⟩
    change (U * V) (hidaProjector I hfin U a) = hidaProjector I hfin U a
    rw [hUV, hidaProjector_apply_self]

theorem hidaProjector_mul_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I M]
    (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    {U₁ U₂ : Module.End R M} (hcomm : Commute U₁ U₂) :
    hidaProjector I hfin (U₁ * U₂) = hidaProjector I hfin U₁ * hidaProjector I hfin U₂ := by
  apply DFunLike.coe_injective; refine IsHausdorff.funext I fun r m ↦ ?_; have := hfin r
  change ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ hidaProjector I hfin (U₁ * U₂)) m =
    ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ hidaProjector I hfin U₁) (hidaProjector I hfin U₂ m)
  rw [hidaProjector_mkQ, hidaProjector_mkQ, LinearMap.comp_apply, LinearMap.comp_apply,
    show (I ^ r • ⊤ : Submodule R M).mkQ (hidaProjector I hfin U₂ m) =
      ((I ^ r • ⊤ : Submodule R M).mkQ ∘ₗ hidaProjector I hfin U₂) m from rfl,
    hidaProjector_mkQ, LinearMap.comp_apply]
  have hmod_mul : modPowEnd I (U₁ * U₂) r = modPowEnd I U₁ r * modPowEnd I U₂ r := by ext x; rfl
  have hmod_comm : Commute (modPowEnd I U₁ r) (modPowEnd I U₂ r) := by
    ext x; change (I ^ r • ⊤ : Submodule R M).mkQ ((U₁ * U₂) x) =
      (I ^ r • ⊤ : Submodule R M).mkQ ((U₂ * U₁) x); rw [hcomm.eq]
  rw [← finIdempotent_eq_pow_factorial (modPowEnd I (U₁ * U₂) r) le_rfl,
    ← finIdempotent_eq_pow_factorial (modPowEnd I U₁ r) le_rfl,
    ← finIdempotent_eq_pow_factorial (modPowEnd I U₂ r) le_rfl, hmod_mul, hmod_comm.mul_pow]; rfl

theorem hidaProjector_of_eigenvalue_isUnit {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) [IsAdicComplete I M]
    (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    (hfinR : ∀ r : ℕ, Finite (R ⧸ I ^ r))
    {U : Module.End R M} {m : M} {a : R} (ha : IsUnit a) (hUm : U m = a • m) :
    hidaProjector I hfin U m = m := by
  have hpow : ∀ n : ℕ, (U ^ n) m = a ^ n • m := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hUm, smul_smul, pow_succ]
  rw [IsHausdorff.eq_iff_smodEq (I := I)]; intro r; have := hfin r; have := hfinR r
  let u : (R ⧸ I ^ r)ˣ := Units.map (Ideal.Quotient.mk (I ^ r)).toMonoidHom ha.unit
  have : Finite (R ⧸ I ^ r)ˣ := Finite.of_injective Units.val Units.val_injective
  let N := max (Nat.card (Module.End R (M ⧸ (I ^ r • ⊤ : Submodule R M)))) (orderOf u)
  have hu1 : u ^ N.factorial = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_factorial (orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)) (le_max_right _ _))
  have hsub : a ^ N.factorial - 1 ∈ I ^ r := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
      show Ideal.Quotient.mk (I ^ r) (a ^ N.factorial) = 1 by
        simpa [u, map_pow] using congrArg Units.val hu1, sub_self]
  change (I ^ r • ⊤ : Submodule R M).mkQ (hidaProjector I hfin U m) =
    (I ^ r • ⊤ : Submodule R M).mkQ m
  have h1 := LinearMap.congr_fun (hidaProjector_mkQ I hfin U r) m
  rw [← finIdempotent_eq_pow_factorial (modPowEnd I U r) (le_max_left _ _)] at h1
  rw [show (I ^ r • ⊤ : Submodule R M).mkQ (hidaProjector I hfin U m) =
      (I ^ r • ⊤ : Submodule R M).mkQ ((U ^ N.factorial) m) from
      h1.trans (LinearMap.congr_fun (modPowEnd_pow_mkQ I U r N.factorial) m), hpow,
    ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    show a ^ N.factorial • m - m = (a ^ N.factorial - 1) • m by rw [sub_smul, one_smul]]
  exact Submodule.smul_mem_smul hsub trivial

theorem hidaProjector_of_eigenvalue_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsAdicComplete I M] (hfin : ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)))
    {U : Module.End R M} {m : M} {a : R} (ha : a ∈ I) (hUm : U m = a • m) :
    hidaProjector I hfin U m = 0 := by
  have hpow : ∀ n : ℕ, (U ^ n) m = a ^ n • m := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hUm, smul_smul, pow_succ]
  rw [IsHausdorff.eq_iff_smodEq (I := I)]; intro r; have := hfin r
  let N := max (Nat.card (Module.End R (M ⧸ (I ^ r • ⊤ : Submodule R M)))) r
  have h1 := LinearMap.congr_fun (hidaProjector_mkQ I hfin U r) m
  rw [← finIdempotent_eq_pow_factorial (modPowEnd I U r) (le_max_left _ _)] at h1
  change (I ^ r • ⊤ : Submodule R M).mkQ (hidaProjector I hfin U m) = 0
  rw [show (I ^ r • ⊤ : Submodule R M).mkQ (hidaProjector I hfin U m) =
      (I ^ r • ⊤ : Submodule R M).mkQ ((U ^ N.factorial) m) from
      h1.trans (LinearMap.congr_fun (modPowEnd_pow_mkQ I U r N.factorial) m), hpow,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right
    ((le_max_right _ _).trans (Nat.self_le_factorial N)) (Ideal.pow_mem_pow ha N.factorial)) trivial

end Lib.HilbertModularForms
