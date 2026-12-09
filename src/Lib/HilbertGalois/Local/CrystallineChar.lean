module

public import Lib.GaloisRep.Main.LocalConditions
import Lib.PadicHodge.Characters
import Lib.PadicHodge.Crystalline.HodgeTateForms
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Lib.PadicHodge.Crystalline.Regularity
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Crystalline and Hodge–Tate properties of unramified characters over `K'`

This file shows that a continuous unramified local character `η : decompGroup Gal(New.Ω/F) A →* K'ˣ`
is crystalline, has `linearFrob` at a Weil pair `(s₀, fL)` killed by `X - C (η s₀)`, and twisting
any `K'`-representation by `η` preserves Hodge–Tate jumps at every embedding `K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ]`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois.Local

open New New.Period New.GaloisRep Polynomial Filter Topology TensorProduct
open scoped NumberField Matrix

section CrystallineChar

variable {ℓ : ℕ} [New.ThePrime ℓ]
  {F : Type} [Field F] [Algebra F New.Ω]
  {A : New.ClosurePlace}
  [L : New.GaloisRep.PadicPlaceEmbedding F A ℓ]
  {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K']

/-- The 1D `K'`-representation of a continuous unramified character `η` is crystalline. -/
lemma isCrystalline_of_unramifiedChar
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    {η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ}
    (hη_cont : Continuous ((Units.map ιK.toMonoidHom).comp η))
    (hη_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A,
      g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1) :
    New.Period.IsCrystalline
      (New.Period.matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp η)) := by
  let D := New.decompGroup Gal(New.Ω/F) A
  let ν : D →* (PadicAlgCl ℓ)ˣ := (Units.map ιK.toMonoidHom).comp η
  let σK : Representation K' D (Fin 1 → K') :=
    New.Period.matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp η)
  let σQ : Representation (PadicAlgCl ℓ) D (Fin 1 → PadicAlgCl ℓ) :=
    New.Period.matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp ν)
  have hσQ_act : ∀ (g : D) (x : Fin 1 → PadicAlgCl ℓ), σQ g x = (ν g).val • x := by
    intro g x; ext i; simp [σQ]
  have h_emb : IsOpenEmbedding L.toGp := L.inducesPlace.2.1
  have hν_inert : ∀ᶠ g : D in 𝓝 1, IsWeilPair (L.toGp g) 0 → ν g = 1 :=
    Filter.Eventually.of_forall fun g hg ↦ by
      have hgI : g.val ∈ New.inertiaGroup Gal(New.Ω/F) A := L.isWeilPair_zero_iff.mp hg
      simp [ν, hη_inert g hgI]
  have hσQ_pcr : IsPotentiallyCrystalline σQ :=
    .of_unramified_char h_emb hη_cont hν_inert hσQ_act
  have hσQ_crys : IsCrystalline σQ := by
    refine hσQ_pcr.isCrystalline_of_inertia_fixes fun s hs ↦ ?_
    have h_kill := isKilledBy_X_sub_C_of_unramified_char h_emb hη_cont hν_inert hσQ_act hs
    have hνs : ν s = 1 := by
      have hsI : s.val ∈ New.inertiaGroup Gal(New.Ω/F) A := L.isWeilPair_zero_iff.mp hs
      simp [ν, hη_inert s hsI]
    have h_eval := h_kill.2
    rw [hνs, Units.val_one] at h_eval
    simpa [sub_eq_zero] using h_eval
  let f : (Fin 1 → K') →ₗ[ℤ_[ℓ]] (Fin 1 → PadicAlgCl ℓ) :=
    (ιK.restrictScalars ℤ_[ℓ]).toLinearMap.compLeft (Fin 1)
  have hf_equiv : ∀ᶠ g : D in ⊤, ∀ x : Fin 1 → K', f (σK g x) = σQ g (f x) :=
    Filter.Eventually.of_forall fun g x ↦ by
      ext i
      simp [f, σK, σQ, ν]
  have hf_inj : ∀ x : Fin 1 → K', (∀ _ : Unit, f x = 0) → x = 0 := by
    intro x hx
    ext i
    exact ιK.injective (by simpa [f] using congrFun (hx ()) i)
  exact IsAdmissible.of_jointly_injective (F := ⊤) (κ := Unit) le_top (fun _ ↦ hσQ_crys)
    (fun _ ↦ f) (fun _ ↦ hf_equiv) hf_inj

/-- For a Weil pair `(L.toGp s₀, fL)`, `X - C (η s₀)` kills the 1D `K'`-representation of a
continuous unramified character `η`. -/
lemma isKilledBy_of_unramifiedChar
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    {η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ}
    (hη_cont : Continuous ((Units.map ιK.toMonoidHom).comp η))
    (hη_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A,
      g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1)
    {s₀ : New.decompGroup Gal(New.Ω/F) A} {fL : ℕ} (hs₀ : IsWeilPair (L.toGp s₀) fL) :
    New.Period.IsKilledBy
      (New.Period.matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp η))
      s₀ fL (X - C (η s₀ : K')) := by
  let D := New.decompGroup Gal(New.Ω/F) A
  let ν : D →* (PadicAlgCl ℓ)ˣ := (Units.map ιK.toMonoidHom).comp η
  let σK : Representation K' D (Fin 1 → K') :=
    New.Period.matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp η)
  let σQ : Representation (PadicAlgCl ℓ) D (Fin 1 → PadicAlgCl ℓ) :=
    New.Period.matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp ν)
  have hσQ_act : ∀ (g : D) (x : Fin 1 → PadicAlgCl ℓ), σQ g x = (ν g).val • x := by
    intro g x; ext i; simp [σQ]
  have h_emb : IsOpenEmbedding L.toGp := L.inducesPlace.2.1
  have hν_inert : ∀ᶠ g : D in 𝓝 1, IsWeilPair (L.toGp g) 0 → ν g = 1 :=
    Filter.Eventually.of_forall fun g hg ↦ by
      have hgI : g.val ∈ New.inertiaGroup Gal(New.Ω/F) A := L.isWeilPair_zero_iff.mp hg
      simp [ν, hη_inert g hgI]
  have hσQ_kill : IsKilledBy σQ s₀ fL (X - C (ν s₀).val) :=
    isKilledBy_X_sub_C_of_unramified_char h_emb hη_cont hν_inert hσQ_act hs₀
  let f : (Fin 1 → K') →ₗ[ℤ_[ℓ]] (Fin 1 → PadicAlgCl ℓ) :=
    (ιK.restrictScalars ℤ_[ℓ]).toLinearMap.compLeft (Fin 1)
  have hf_equiv : ∀ᶠ g : D in ⊤, ∀ x : Fin 1 → K', f (σK g x) = σQ g (f x) :=
    Filter.Eventually.of_forall fun g x ↦ by
      ext i
      simp [f, σK, σQ, ν]
  have hf_inj : ∀ x : Fin 1 → K', (∀ _ : Unit, f x = 0) → x = 0 := by
    intro x hx
    ext i
    exact ιK.injective (by simpa [f] using congrFun (hx ()) i)
  have h_map : Polynomial.map ιK.toRingHom (X - C (η s₀ : K')) = X - C (ν s₀).val := by
    simp [ν]
  exact IsKilledBy.of_jointly_injective (F := ⊤) (κ := Unit) hs₀ (fun _ ↦ f) (fun _ ↦ hf_equiv)
    hf_inj le_top (fun _ ↦ hσQ_kill) h_map (fun _ a x ↦ by ext i; simp [f])

/-- Twisting a `K'`-representation by a continuous unramified character `η` preserves Hodge–Tate
jumps at every embedding `γ : K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ]`. -/
lemma jump_twist_unramifiedChar [Module.Finite ℚ_[ℓ] K']
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    {η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ}
    (hη_cont : Continuous ((Units.map ιK.toMonoidHom).comp η))
    (hη_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A,
      g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1)
    {T : Type*} [AddCommGroup T] [Module K' T] [Module ℤ_[ℓ] T] [IsScalarTower ℤ_[ℓ] K' T]
    {ρ ρ' : Representation K' (New.decompGroup Gal(New.Ω/F) A) T}
    (h_twist : ∀ (g : New.decompGroup Gal(New.Ω/F) A) (x : T), ρ' g x = (η g : K') • ρ g x)
    (γ : K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) :
    New.Period.jump ρ' γ u = New.Period.jump ρ γ u := by
  let D := New.decompGroup Gal(New.Ω/F) A
  have _ : Algebra.IsAlgebraic ℤ_[ℓ] K' :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (Algebra.IsAlgebraic.of_finite ℚ_[ℓ] K')
  obtain ⟨δ, hδ⟩ := New.Period.exists_algHom_lift γ
  let δQ : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := δ.extendScalarsOfIsLocalization ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  let eK : K' ≃ₐ[ℚ_[ℓ]] ιK.fieldRange := AlgEquiv.ofInjectiveField ιK
  let σHom : PadicAlgCl ℓ →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ :=
    (δQ.comp eK.symm.toAlgHom).liftNormal (PadicAlgCl ℓ)
  let σ : New.Gp ℓ := σHom.restrictNormal' (PadicAlgCl ℓ)
  have hδ_eq (x : K') : δ x = σ (ιK x) := by
    have h1 : δQ x = δ x := rfl
    have h2 : σ (ιK x) = σHom (ιK x) := by
      simpa [σ, AlgHom.restrictNormal'] using AlgHom.restrictNormal_commutes σHom (PadicAlgCl ℓ) (ιK x)
    have hmem : ιK x ∈ ιK.fieldRange := ⟨x, rfl⟩
    have h3 : σHom (ιK x) = (δQ.comp eK.symm.toAlgHom) ⟨ιK x, hmem⟩ :=
      AlgHom.liftNormal_commutes (δQ.comp eK.symm.toAlgHom) (PadicAlgCl ℓ) ⟨ιK x, hmem⟩
    have h4 : eK.symm ⟨ιK x, hmem⟩ = x := eK.symm_apply_apply x
    rw [← h1, h2, h3, AlgHom.comp_apply]
    exact congrArg δQ h4.symm
  let νδ : D →* (PadicAlgCl ℓ)ˣ := (Units.map δQ.toMonoidHom).comp η
  have hνδ_eq : νδ = (Units.map σ.toMonoidHom).comp ((Units.map ιK.toMonoidHom).comp η) := by
    ext g; exact hδ_eq (η g : K')
  have hνδ_cont : Continuous νδ := by
    rw [hνδ_eq]
    have hσ_cont : Continuous (fun x : PadicAlgCl ℓ ↦ σ x) := continuous_const_smul σ
    exact hσ_cont.units_map.comp hη_cont
  have hνδ_inert : ∀ᶠ g : D in 𝓝 1, IsWeilPair (L.toGp g) 0 → νδ g = 1 :=
    Filter.Eventually.of_forall fun g hg ↦ by
      have hgI : g.val ∈ New.inertiaGroup Gal(New.Ω/F) A := L.isWeilPair_zero_iff.mp hg
      simp [νδ, hη_inert g hgI]
  obtain ⟨O, y, hy, -, h_near⟩ :=
    New.Period.exists_period_of_character L.inducesPlace.2.1 hνδ_cont hνδ_inert
  let incl : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ] := IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]
  let Θ : Ainf ⊗[ℤ_[ℓ]] O.val →ₐ[ℤ_[ℓ]] ℂ_[ℓ] :=
    Algebra.TensorProduct.productMap
      ((thetaBPlus.restrictScalars ℤ_[ℓ]).comp (IsScalarTower.toAlgHom ℤ_[ℓ] Ainf BPlus))
      (incl.comp O.val.val)
  obtain ⟨S, hS⟩ := y.exists_finset
  have h_coef : ∀ᶠ g : D in nearOne D, ∀ i ∈ S, L.toGp g i.2.val = i.2.val :=
    S.eventually_all.2 fun i _ ↦ eventually_nearOne_apply_eq D i.2.val
  have h_period : ∀ᶠ g : D in nearOne D,
      γ (η g⁻¹ : K') * Θ y = (χ g ^ (-0 : ℤ)).val • L.toGp g • Θ y := by
    filter_upwards [h_near, h_coef] with g ⟨o, h_line, ho⟩ h_fix
    have hγ_inv : γ (η g⁻¹ : K') = incl (νδ g⁻¹).val := by
      have h1 : γ (η g⁻¹ : K') = incl (δ (η g⁻¹ : K')) := hδ _
      rw [h1]; rfl
    rw [hγ_inv, ← ho]
    have hΘ_smul : Θ (L.toGp g • y) = L.toGp g • Θ y := by
      rw [hS, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h_tmul : L.toGp g • (i.1 ⊗ₜ[ℤ_[ℓ]] i.2) = (L.toGp g • i.1) ⊗ₜ[ℤ_[ℓ]] i.2 := rfl
      rw [h_tmul]
      have h_fix' : L.toGp g • (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] i.2.val) =
          algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] i.2.val := by
        simpa [← PadicComplex.coe_eq] using congrArg (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) (h_fix i hi)
      simp [Θ, incl, h_fix']
    have h_eq : L.toGp g • Θ y = Θ (1 ⊗ₜ[ℤ_[ℓ]] o * y) := by
      rw [← hΘ_smul]
      exact congrArg Θ h_line
    simpa [Θ, incl] using h_eq.symm
  have h_twist_inv : ∀ (g : D) (x : T), ρ g x = (η g⁻¹ : K') • ρ' g x := by
    intro g x
    rw [h_twist g x, smul_smul, map_inv, Units.inv_mul, one_smul]
  simpa using (New.Period.jump_twist_of_period (ρ := ρ') (ρ' := ρ) (γ := γ) (u := u) (v := 0)
    (fun g ↦ (η g⁻¹ : K')) (hy.map Θ).ne_zero h_period h_twist_inv).symm

end CrystallineChar

end Lib.HilbertGalois.Local
