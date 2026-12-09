module

public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupForms
import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipal
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# `GradedModularRing` for Finite-Index Subgroups (`SubgroupModularRing`)

For `Γ ≤ G ≤ GL2Plus F` with `Γ` the kernel of a surjection `π : G →* Q` onto a finite abelian
group `Q` of order `m`:

1. `finrank_subgroupFormsEigenspace_le`: every `π`-character eigenspace of `M_N(Γ)` injects into
   `M_{mN}(G)` via `f ↦ f * h ^ (m - 1)`.
2. `finrank_classicalSubgroupForms_le_card_mul`: `M_N(Γ)` is the sum of its `m` character
   eigenspaces (Fourier inversion on `Q`), so `dim M_N(Γ) ≤ m * dim M_{mN}(G)`.
3. `exists_card_finrank_bound`: the same bound for any finite-index `Γ ≤ G` containing all
   commutators of `G`.
4. `finiteDimensional_and_isLittleO_of_commutator_le` and `subgroupGradedModularRing`:
   finite-dimensionality, `o(N^{g+1})` growth and the `GradedModularRing` of
   `ClassicalSubgroupForms Γ` for every `Γ` containing such a subgroup of `GammaPrincipal P 𝔪 c`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem slash_pow (k : ℤ) (γ : GL (Fin 2) F) (φ : HilbertHalfSpace F → ℂ) (n : ℕ) :
    slash ((n : ℤ) * k) γ (fun z ↦ φ z ^ n) = fun z ↦ slash k γ φ z ^ n := by
  induction n with
  | zero => simpa using slash_zero_one γ
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) * k = (n : ℤ) * k + k by push_cast; ring]
    have h := slash_add_weight ((n : ℤ) * k) k γ (fun z ↦ φ z ^ n) φ
    rw [ih] at h
    simpa [pow_succ] using h

section CharacterDecomposition

variable {G Γ : Subgroup (GL (Fin 2) F)} {Q : Type} [CommGroup Q] [Fintype Q]

/-- The `ψ`-eigenspace of `ClassicalSubgroupForms Γ N` under `slash N g`, `g ∈ G`. -/
def subgroupFormsEigenspace (Γ : Subgroup (GL (Fin 2) F)) (π : G →* Q)
    (ψ : AddChar (Additive Q) ℂ) (N : ℤ) : Submodule ℂ (HilbertHalfSpace F → ℂ) :=
  ClassicalSubgroupForms Γ N ⊓ ⨅ g : G,
    LinearMap.ker (slashLinear N (g : GL (Fin 2) F) - ψ (Additive.ofMul (π g)) • LinearMap.id)

omit [Fintype Q] in
theorem mem_subgroupFormsEigenspace_iff {π : G →* Q} {ψ : AddChar (Additive Q) ℂ} {N : ℤ}
    {f : HilbertHalfSpace F → ℂ} :
    f ∈ subgroupFormsEigenspace Γ π ψ N ↔ f ∈ ClassicalSubgroupForms Γ N ∧
      ∀ g : G, slash N (g : GL (Fin 2) F) f = ψ (Additive.ofMul (π g)) • f := by
  simp only [subgroupFormsEigenspace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, slashLinear_apply, sub_eq_zero]

omit [NumberField F] [NumberField.IsTotallyReal F] [Fintype Q] in
theorem conj_mem_of_ker (hΓG : Γ ≤ G) (π : G →* Q)
    (hker : ∀ g : G, π g = 1 ↔ (g : GL (Fin 2) F) ∈ Γ) (g : G) {γ : GL (Fin 2) F} (hγ : γ ∈ Γ) :
    (g : GL (Fin 2) F) * γ * (g : GL (Fin 2) F)⁻¹ ∈ Γ := by
  have h1 : π (g * ⟨γ, hΓG hγ⟩ * g⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, (hker ⟨γ, hΓG hγ⟩).mpr hγ, mul_one, mul_inv_cancel]
  exact (hker _).mp h1

omit [Fintype Q] in
theorem slash_eq_of_map_eq (hG : G ≤ GL2Plus F) (π : G →* Q)
    (hker : ∀ g : G, π g = 1 ↔ (g : GL (Fin 2) F) ∈ Γ) {g g' : G} (h : π g = π g') {N : ℤ}
    {f : HilbertHalfSpace F → ℂ} (hf : f ∈ ClassicalSubgroupForms Γ N) :
    slash N (g : GL (Fin 2) F) f = slash N (g' : GL (Fin 2) F) f := by
  have hγ : ((g' * g⁻¹ : G) : GL (Fin 2) F) ∈ Γ :=
    (hker _).mp (by rw [map_mul, map_inv, h, mul_inv_cancel])
  have hfγ := (mem_classicalSubgroupForms_iff.mp hf).1 _ hγ
  have heq : (g' : GL (Fin 2) F) = ((g' * g⁻¹ : G) : GL (Fin 2) F) * g := by simp
  conv_rhs => rw [heq, slash_mul N (hG (g' * g⁻¹).2) (hG g.2), hfγ]

/-- Each character eigenspace of `M_N(Γ)` injects into `M_{mN}(G)`, `m = |Q|`, through
`f ↦ f * h ^ (m - 1)` for a fixed nonzero eigenform `h`. -/
theorem finrank_subgroupFormsEigenspace_le (π : G →* Q) (ψ : AddChar (Additive Q) ℂ) (N : ℤ)
    [FiniteDimensional ℂ (ClassicalSubgroupForms G ((Fintype.card Q : ℤ) * N))] :
    FiniteDimensional ℂ (subgroupFormsEigenspace Γ π ψ N) ∧
      Module.finrank ℂ (subgroupFormsEigenspace Γ π ψ N) ≤
        Module.finrank ℂ (ClassicalSubgroupForms G ((Fintype.card Q : ℤ) * N)) := by
  have hm_pos : 0 < Fintype.card Q := Fintype.card_pos
  by_cases hbot : subgroupFormsEigenspace Γ π ψ N = ⊥
  · rw [hbot]; exact ⟨inferInstance, by simp⟩
  obtain ⟨h, hh_mem, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨hhΓ, hh_eig⟩ := mem_subgroupFormsEigenspace_iff.mp hh_mem
  have hweight : N + ((Fintype.card Q - 1 : ℕ) : ℤ) * N = (Fintype.card Q : ℤ) * N := by
    rw [Nat.cast_sub hm_pos]; push_cast; ring
  have hpowΓ := classicalSubgroupForms_pow_mem hhΓ (Fintype.card Q - 1)
  have hmem (f : HilbertHalfSpace F → ℂ) (hf : f ∈ subgroupFormsEigenspace Γ π ψ N) :
      (fun z ↦ f z * h z ^ (Fintype.card Q - 1)) ∈
        ClassicalSubgroupForms G ((Fintype.card Q : ℤ) * N) := by
    obtain ⟨hfΓ, hf_eig⟩ := mem_subgroupFormsEigenspace_iff.mp hf
    have hprod := classicalSubgroupForms_mul_mem hfΓ hpowΓ
    rw [hweight] at hprod
    refine mem_classicalSubgroupForms_of_invariant hprod fun g hg ↦ ?_
    have hχ : ψ (Additive.ofMul (π ⟨g, hg⟩)) * ψ (Additive.ofMul (π ⟨g, hg⟩)) ^
        (Fintype.card Q - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hm_pos, ← AddChar.map_nsmul_eq_pow,
        ← Fintype.card_additive Q, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
    have hf_g : slash N g f = ψ (Additive.ofMul (π ⟨g, hg⟩)) • f := hf_eig ⟨g, hg⟩
    have hh_g : slash N g h = ψ (Additive.ofMul (π ⟨g, hg⟩)) • h := hh_eig ⟨g, hg⟩
    rw [← hweight, slash_add_weight, slash_pow, hf_g, hh_g]
    ext z
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, mul_mul_mul_comm, hχ, one_mul]
  let L : subgroupFormsEigenspace Γ π ψ N →ₗ[ℂ]
      ClassicalSubgroupForms G ((Fintype.card Q : ℤ) * N) :=
    { toFun := fun f ↦ ⟨fun z ↦ f.1 z * h z ^ (Fintype.card Q - 1), hmem f.1 f.2⟩
      map_add' := fun a b ↦ Subtype.ext (funext fun z ↦ by simp [add_mul])
      map_smul' := fun c a ↦ Subtype.ext (funext fun z ↦ by simp [mul_assoc]) }
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun f hf ↦ by
    have hz : ∀ z, f.1 z * h z ^ (Fintype.card Q - 1) = 0 := fun z ↦
      congrFun (congrArg Subtype.val hf) z
    have hf_hol := (mem_classicalSubgroupForms_iff.mp
      (mem_subgroupFormsEigenspace_iff.mp f.2).1).2.1
    rcases mul_eq_zero_of_isHolomorphic hf_hol (mem_classicalSubgroupForms_iff.mp hpowΓ).2.1 hz
      with h0 | h0
    · exact Subtype.ext h0
    · exact (hh_ne (funext fun z ↦ eq_zero_of_pow_eq_zero (congrFun h0 z))).elim
  exact ⟨FiniteDimensional.of_injective L hL, LinearMap.finrank_le_finrank_of_injective hL⟩

/-- **Character decomposition bound:** if `Γ ≤ G` is the kernel of a surjection `π : G →* Q` onto
a finite abelian group of order `m`, then `dim M_N(Γ) ≤ m * dim M_{mN}(G)`. -/
theorem finrank_classicalSubgroupForms_le_card_mul (hG : G ≤ GL2Plus F) (hΓG : Γ ≤ G)
    (π : G →* Q) (hsurj : Function.Surjective π)
    (hker : ∀ g : G, π g = 1 ↔ (g : GL (Fin 2) F) ∈ Γ) (N : ℤ)
    [FiniteDimensional ℂ (ClassicalSubgroupForms G ((Fintype.card Q : ℤ) * N))] :
    FiniteDimensional ℂ (ClassicalSubgroupForms Γ N) ∧
      Module.finrank ℂ (ClassicalSubgroupForms Γ N) ≤ Fintype.card Q *
        Module.finrank ℂ (ClassicalSubgroupForms G ((Fintype.card Q : ℤ) * N)) := by
  classical
  have hm_ne : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let s : Q → G := Function.surjInv hsurj
  have hs (q : Q) : π (s q) = q := Function.surjInv_eq hsurj q
  have hstab (g : G) {f : HilbertHalfSpace F → ℂ} (hf : f ∈ ClassicalSubgroupForms Γ N) :
      slash N (g : GL (Fin 2) F) f ∈ ClassicalSubgroupForms Γ N :=
    slash_mem_classicalSubgroupForms (hΓG.trans hG) (hG g.2)
      (fun γ hγ ↦ conj_mem_of_ker hΓG π hker g hγ) hf
  let e (ψ : AddChar (Additive Q) ℂ) (f : HilbertHalfSpace F → ℂ) : HilbertHalfSpace F → ℂ :=
    (Fintype.card Q : ℂ)⁻¹ • ∑ q : Q, ψ (Additive.ofMul q⁻¹) • slash N (s q : GL (Fin 2) F) f
  have he_mem (ψ : AddChar (Additive Q) ℂ) {f : HilbertHalfSpace F → ℂ}
      (hf : f ∈ ClassicalSubgroupForms Γ N) : e ψ f ∈ subgroupFormsEigenspace Γ π ψ N := by
    refine mem_subgroupFormsEigenspace_iff.mpr ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _
      fun q _ ↦ Submodule.smul_mem _ _ (hstab (s q) hf)), fun g ↦ ?_⟩
    have hshift (q : Q) : slash N (g : GL (Fin 2) F) (slash N (s q : GL (Fin 2) F) f) =
        slash N (s (q * π g) : GL (Fin 2) F) f := by
      rw [← slash_mul N (hG (s q).2) (hG g.2)]
      exact slash_eq_of_map_eq hG π hker (g := s q * g) (g' := s (q * π g))
        (by rw [map_mul, hs, hs]) hf
    have hlin : slash N (g : GL (Fin 2) F) (e ψ f) = (Fintype.card Q : ℂ)⁻¹ •
        ∑ q : Q, ψ (Additive.ofMul q⁻¹) • slash N (s (q * π g) : GL (Fin 2) F) f := by
      change slashLinear N (g : GL (Fin 2) F) ((Fintype.card Q : ℂ)⁻¹ •
        ∑ q : Q, ψ (Additive.ofMul q⁻¹) • slash N (s q : GL (Fin 2) F) f) = _
      rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, slashLinear_apply, hshift q]
    have hre : ∑ q : Q, ψ (Additive.ofMul q⁻¹) • slash N (s (q * π g) : GL (Fin 2) F) f =
        ∑ q : Q, ψ (Additive.ofMul (q * (π g)⁻¹)⁻¹) • slash N (s q : GL (Fin 2) F) f := by
      rw [← Equiv.sum_comp (Equiv.mulRight (π g))
        (fun q ↦ ψ (Additive.ofMul (q * (π g)⁻¹)⁻¹) • slash N (s q : GL (Fin 2) F) f)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp
    have hfac : ∑ q : Q, ψ (Additive.ofMul (q * (π g)⁻¹)⁻¹) • slash N (s q : GL (Fin 2) F) f =
        ψ (Additive.ofMul (π g)) •
          ∑ q : Q, ψ (Additive.ofMul q⁻¹) • slash N (s q : GL (Fin 2) F) f := by
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [show (q * (π g)⁻¹)⁻¹ = π g * q⁻¹ by rw [mul_inv_rev, inv_inv], ofMul_mul,
        AddChar.map_add_eq_mul]
    rw [hlin, hre, hfac]
    exact smul_comm _ _ _
  have hdecomp {f : HilbertHalfSpace F → ℂ} (hf : f ∈ ClassicalSubgroupForms Γ N) :
      ∑ ψ : AddChar (Additive Q) ℂ, e ψ f = f := by
    have h1 : ∑ ψ : AddChar (Additive Q) ℂ, e ψ f = (Fintype.card Q : ℂ)⁻¹ • ∑ q : Q,
        (∑ ψ : AddChar (Additive Q) ℂ, ψ (Additive.ofMul q⁻¹)) •
          slash N (s q : GL (Fin 2) F) f := by
      have hcomm : ∑ q : Q, ∑ ψ : AddChar (Additive Q) ℂ,
          ψ (Additive.ofMul q⁻¹) • slash N (s q : GL (Fin 2) F) f =
          ∑ ψ : AddChar (Additive Q) ℂ, ∑ q : Q,
            ψ (Additive.ofMul q⁻¹) • slash N (s q : GL (Fin 2) F) f := Finset.sum_comm
      simp only [e, Finset.sum_smul]
      rw [hcomm]
      exact Finset.smul_sum.symm
    have h2 (q : Q) : (∑ ψ : AddChar (Additive Q) ℂ, ψ (Additive.ofMul q⁻¹)) =
        if q = 1 then (Fintype.card Q : ℂ) else 0 := by
      rw [AddChar.sum_apply_eq_ite]
      simp
    rw [h1]
    simp only [h2, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    exact (mem_classicalSubgroupForms_iff.mp hf).1 _ ((hker (s 1)).mp (hs 1))
  have hE (ψ : AddChar (Additive Q) ℂ) := finrank_subgroupFormsEigenspace_le (Γ := Γ) π ψ N
  have hEfin (ψ : AddChar (Additive Q) ℂ) :
      FiniteDimensional ℂ (subgroupFormsEigenspace Γ π ψ N) := (hE ψ).1
  let Φ : (∀ ψ : AddChar (Additive Q) ℂ, subgroupFormsEigenspace Γ π ψ N) →ₗ[ℂ]
      (HilbertHalfSpace F → ℂ) :=
    ∑ ψ, (subgroupFormsEigenspace Γ π ψ N).subtype ∘ₗ LinearMap.proj ψ
  have hle : ClassicalSubgroupForms Γ N ≤ LinearMap.range Φ := fun f hf ↦
    ⟨fun ψ ↦ ⟨e ψ f, he_mem ψ hf⟩, by simp [Φ, hdecomp hf]⟩
  have hfin : FiniteDimensional ℂ (ClassicalSubgroupForms Γ N) :=
    Submodule.finiteDimensional_of_le hle
  refine ⟨hfin, ?_⟩
  calc Module.finrank ℂ (ClassicalSubgroupForms Γ N)
      ≤ Module.finrank ℂ (LinearMap.range Φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (∀ ψ : AddChar (Additive Q) ℂ, subgroupFormsEigenspace Γ π ψ N) :=
        LinearMap.finrank_range_le Φ
    _ = ∑ ψ : AddChar (Additive Q) ℂ, Module.finrank ℂ (subgroupFormsEigenspace Γ π ψ N) :=
        Module.finrank_pi_fintype ℂ
    _ ≤ ∑ _ψ : AddChar (Additive Q) ℂ,
          Module.finrank ℂ (ClassicalSubgroupForms G ((Fintype.card Q : ℤ) * N)) :=
        Finset.sum_le_sum fun ψ _ ↦ (hE ψ).2
    _ = Fintype.card Q *
          Module.finrank ℂ (ClassicalSubgroupForms G ((Fintype.card Q : ℤ) * N)) := by
        simp

end CharacterDecomposition

section QuotientAssembly

variable {G Γ : Subgroup (GL (Fin 2) F)}

/-- For a finite-index `Γ ≤ G` containing all commutators of `G`, there is `m > 0` (the index)
with `dim M_N(Γ) ≤ m * dim M_{mN}(G)` for every weight `N`. -/
theorem exists_card_finrank_bound (hG : G ≤ GL2Plus F) (hΓG : Γ ≤ G)
    [(Γ.subgroupOf G).FiniteIndex] (hcomm : ∀ g ∈ G, ∀ h ∈ G, g * h * g⁻¹ * h⁻¹ ∈ Γ) :
    ∃ m : ℕ, 0 < m ∧ ∀ N : ℤ, FiniteDimensional ℂ (ClassicalSubgroupForms G ((m : ℤ) * N)) →
      FiniteDimensional ℂ (ClassicalSubgroupForms Γ N) ∧
        Module.finrank ℂ (ClassicalSubgroupForms Γ N) ≤
          m * Module.finrank ℂ (ClassicalSubgroupForms G ((m : ℤ) * N)) := by
  have hH_mem (g : G) : g ∈ Γ.subgroupOf G ↔ (g : GL (Fin 2) F) ∈ Γ := Subgroup.mem_subgroupOf
  have hcommH (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Γ.subgroupOf G :=
    (hH_mem _).mpr (by simpa using hcomm a a.2 b b.2)
  have hnormal : (Γ.subgroupOf G).Normal := ⟨fun n hn g ↦ by
    rw [show g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n by group]
    exact (Γ.subgroupOf G).mul_mem (hcommH g n) hn⟩
  let _ : CommGroup (G ⧸ Γ.subgroupOf G) :=
    { (inferInstance : Group (G ⧸ Γ.subgroupOf G)) with
      mul_comm := fun x y ↦ by
        induction x using QuotientGroup.induction_on with | _ a
        induction y using QuotientGroup.induction_on with | _ b
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
          show (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ * (a⁻¹)⁻¹ by group]
        exact hcommH b⁻¹ a⁻¹ }
  let _ : Fintype (G ⧸ Γ.subgroupOf G) := Fintype.ofFinite _
  refine ⟨Fintype.card (G ⧸ Γ.subgroupOf G), Fintype.card_pos, fun N hN ↦ ?_⟩
  exact finrank_classicalSubgroupForms_le_card_mul hG hΓG (QuotientGroup.mk' (Γ.subgroupOf G))
    (QuotientGroup.mk'_surjective _)
    (fun g ↦ by rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hH_mem g) N

/-- Transfer of `o(N^{d+1})` growth along `dim M_N(Γ) ≤ m * dim M_{mN}(G)`. -/
theorem finrank_classicalSubgroupForms_isLittleO {d m : ℕ} (hm : 0 < m)
    (hGo : (fun N : ℕ ↦ (Module.finrank ℂ (ClassicalSubgroupForms G (N : ℤ)) : ℝ)) =o[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (d + 1))
    (hbound : ∀ N : ℕ, Module.finrank ℂ (ClassicalSubgroupForms Γ (N : ℤ)) ≤
      m * Module.finrank ℂ (ClassicalSubgroupForms G ((m : ℤ) * (N : ℤ)))) :
    (fun N : ℕ ↦ (Module.finrank ℂ (ClassicalSubgroupForms Γ (N : ℤ)) : ℝ)) =o[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (d + 1) := by
  have htend : Tendsto (fun N : ℕ ↦ m * N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N hm) tendsto_id
  have h1 := hGo.comp_tendsto htend
  have h2 : ((fun N : ℕ ↦ (N : ℝ) ^ (d + 1)) ∘ fun N : ℕ ↦ m * N) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (d + 1) :=
    IsBigO.of_bound ((m : ℝ) ^ (d + 1)) (Eventually.of_forall fun N ↦ by
      simp only [Function.comp_apply, Nat.cast_mul, mul_pow, norm_mul, norm_pow,
        Real.norm_natCast, le_refl])
  have h3 : (fun N : ℕ ↦ (Module.finrank ℂ (ClassicalSubgroupForms Γ (N : ℤ)) : ℝ)) =O[atTop]
      ((fun N : ℕ ↦ (Module.finrank ℂ (ClassicalSubgroupForms G (N : ℤ)) : ℝ)) ∘
        fun N : ℕ ↦ m * N) :=
    IsBigO.of_bound (m : ℝ) (Eventually.of_forall fun N ↦ by
      have h := hbound N
      rw [← Nat.cast_mul] at h
      simp only [Function.comp_apply, Real.norm_natCast]
      exact_mod_cast h)
  exact h3.trans_isLittleO (h1.trans_isBigO h2)

/-- **Finite-dimensionality and `o(N^{g+1})` growth for subgroups of `GammaPrincipal P 𝔪 c`:**
for any `Γ` containing a finite-index subgroup `Γ₁ ≤ GammaPrincipal P 𝔪 c` which itself contains
all commutators of `GammaPrincipal P 𝔪 c`. -/
theorem finiteDimensional_and_isLittleO_of_commutator_le (P : PolarizationData F)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {Γ₁ Γ : Subgroup (GL (Fin 2) F)}
    (hΓ₁G : Γ₁ ≤ GammaPrincipal P 𝔪 c) [(Γ₁.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex]
    (hcomm : ∀ g ∈ GammaPrincipal P 𝔪 c, ∀ h ∈ GammaPrincipal P 𝔪 c, g * h * g⁻¹ * h⁻¹ ∈ Γ₁)
    (hΓ : Γ₁ ≤ Γ) :
    (∀ k : ℤ, FiniteDimensional ℂ (ClassicalSubgroupForms Γ k)) ∧
      (fun N : ℕ ↦ (Module.finrank ℂ (ClassicalSubgroupForms Γ (N : ℤ)) : ℝ)) =o[atTop]
        fun N : ℕ ↦ (N : ℝ) ^ (Fintype.card (InfinitePlace F) + 1) := by
  have hG : GammaPrincipal P 𝔪 c ≤ GL2Plus F := inf_le_left
  obtain ⟨m, hm, hb⟩ := exists_card_finrank_bound hG hΓ₁G hcomm
  have hb₁ (k : ℤ) := hb k (finiteDimensional_classicalPrincipalForms P ((m : ℤ) * k) 𝔪 c)
  have hfin (k : ℤ) : FiniteDimensional ℂ (ClassicalSubgroupForms Γ k) :=
    have := (hb₁ k).1
    Submodule.finiteDimensional_of_le (classicalSubgroupForms_anti hΓ k)
  refine ⟨hfin, finrank_classicalSubgroupForms_isLittleO hm
    (finrank_classicalPrincipalForms_isLittleO P 𝔪 c) fun N ↦ ?_⟩
  have := (hb₁ (N : ℤ)).1
  exact (Submodule.finrank_mono (classicalSubgroupForms_anti hΓ (N : ℤ))).trans (hb₁ (N : ℤ)).2

/-- The `GradedModularRing` of `ClassicalSubgroupForms Γ` inside `HolomorphicHalfSpaceRing F`. -/
def subgroupGradedModularRing (Γ : Subgroup (GL (Fin 2) F))
    (hfin : ∀ k : ℤ, FiniteDimensional ℂ (ClassicalSubgroupForms Γ k))
    (ho : (fun N : ℕ ↦ (Module.finrank ℂ (ClassicalSubgroupForms Γ (N : ℤ)) : ℝ)) =o[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (Fintype.card (InfinitePlace F) + 1)) :
    GradedModularRing (Fintype.card (InfinitePlace F)) :=
  { Ring := HolomorphicHalfSpaceRing F
    isDomain := isDomain_holomorphicHalfSpaceRing
    M := fun k ↦ classicalSubgroupSubmodule Γ k
    one_mem := classicalSubgroupSubmodule_one_mem Γ
    mul_mem := fun hx hy ↦ classicalSubgroupSubmodule_mul_mem hx hy
    finiteDim := fun N ↦
      have := hfin (N : ℤ)
      (classicalSubgroupEquiv Γ (N : ℤ)).symm.finiteDimensional
    dim_subpoly := by simpa [finrank_classicalSubgroupSubmodule_eq] using ho }

end QuotientAssembly

end Lib.HilbertModularForms.Silliman.Rationality
