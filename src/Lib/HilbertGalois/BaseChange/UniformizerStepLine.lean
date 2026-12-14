module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.BaseChange.UniformizerStepArtin
public import Lib.HilbertGalois.Glue.GaloisFixingSubgroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Lib.ClassField.Local.ArtinMap
import Lib.HilbertGalois.BaseChange.UniformizerStepHelpers
import Lib.HilbertGalois.BaseChange.UniformizerTower
import Lib.HilbertGalois.Glue.GlueDvrHelpers
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Connected.Separation

/-!
# The ordinary-line predicate along one Galois step `L₁ / F`

`IsUniformizerOrdinaryLine` (the 1D `D_A`-stable line `V_x` at a uniformizer `x`) and its three
transfer properties along a Galois extension `L₁ / F` with `w₁ ∣ v`, `w₁.q = v.q`:
1. `IsUniformizerOrdinaryLine.restrict`: a line over `F` at `x = N x₁` is a line over `L₁` at `x₁`.
2. `IsUniformizerOrdinaryLine.conj_restrict`: `D_F`-translates of a line over `L₁` are lines over
   `L₁` (conjugation on local Artin symbols preserves norms).
3. `IsUniformizerOrdinaryLine.descend`: a `D_F`-stable line over `L₁` is a line over `F`
   (norm functoriality + topological commutator descent).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Glue
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section UniformizerStepLine

/-- Predicate for the unique 1D `decompGroup`-stable line `V` of `dualDecompRepK ρ A` at a
uniformizer `x` with Frobenius eigenvalue `α_v` and trivial action on `localArtin(ker χ_v)`. -/
def IsUniformizerOrdinaryLine {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {O' : Type} [CommRing O'] [IsDomain O']
    (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') (ω : (New.𝔸f F)ˣ →* ℂˣ) (α_v : O')
    {v : New.FinPlace F} (A : New.ClosurePlace) (x : (New.LocField v)ˣ)
    (V : Submodule (FractionRing O') (Fin 2 → FractionRing O')) : Prop :=
  Module.finrank (FractionRing O') V = 1 ∧
  ∃ η : New.decompGroup Gal(New.Ω/F) A →* (FractionRing O')ˣ,
    (∀ g : New.decompGroup Gal(New.Ω/F) A, ∀ y ∈ V,
      (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y =
        (η g : FractionRing O') • y) ∧
    (∀ s : New.decompGroup Gal(New.Ω/F) A,
      New.localArtin Gal(New.Ω/F) A v x = s →
        (η s : FractionRing O') = algebraMap O' (FractionRing O') α_v) ∧
    (∀ (u : (New.LocInt v)ˣ) (g : New.decompGroup Gal(New.Ω/F) A),
      localUnitChar ω v u = 1 →
      New.localArtin Gal(New.Ω/F) A v (Units.map (New.LocInt v).subtype.toMonoidHom u) = g →
        η g = 1)

variable {F L₁ : Type} [Field F] [NumberField F] [Algebra F New.Ω]
  [Field L₁] [NumberField L₁] [Algebra F L₁] [Algebra L₁ New.Ω] [IsScalarTower F L₁ New.Ω]
  {O' : Type} [CommRing O'] [IsDomain O'] {v : New.FinPlace F} {w₁ : New.FinPlace L₁}
  {A : New.ClosurePlace} {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} {ω : (New.𝔸f F)ˣ →* ℂˣ} {α_v : O'}
  {x : (New.LocField v)ˣ} {x₁ : (New.LocField w₁)ˣ}
  {V : Submodule (FractionRing O') (Fin 2 → FractionRing O')}

omit [NumberField F] [NumberField L₁] in
/-- The dual local representation of `ρ|_{L₁}` is that of `ρ` composed with `decompIncl`. -/
theorem dualDecompRepK_comp_eq (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') (A : New.ClosurePlace)
    (h : New.decompGroup Gal(New.Ω/L₁) A) :
    dualDecompRepK
      (ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp (galoisFixingEquiv F L₁).toMonoidHom)) A h =
      dualDecompRepK ρ A (decompIncl F L₁ A h) :=
  rfl

omit [NumberField F] [NumberField L₁] in
private lemma decompIncl_injective (A : New.ClosurePlace) :
    Function.Injective (decompIncl F L₁ A) := fun _ _ hab ↦
  Subtype.ext <| (galoisFixingEquiv F L₁).injective <| Subtype.ext <|
    congrArg (fun x : New.decompGroup Gal(New.Ω/F) A ↦ (x : Gal(New.Ω/F))) hab

omit [IsDomain O'] in
private lemma eq_one_of_mem_closure_commutator
    {k : Type} [Field k] [NumberField k] [Algebra k New.Ω]
    {ω' : (New.𝔸f k)ˣ →* ℂˣ} {u : New.FinPlace k} {B : New.ClosurePlace}
    {η : New.decompGroup Gal(New.Ω/k) B →* (FractionRing O')ˣ}
    (hη_ker : ∀ (z : (New.LocInt u)ˣ) (g : New.decompGroup Gal(New.Ω/k) B),
      localUnitChar ω' u z = 1 →
      New.localArtin Gal(New.Ω/k) B u (Units.map (New.LocInt u).subtype.toMonoidHom z) = g →
        η g = 1)
    {t : New.decompGroup Gal(New.Ω/k) B}
    (ht : t ∈ (commutator (New.decompGroup Gal(New.Ω/k) B)).topologicalClosure) :
    η t = 1 :=
  hη_ker 1 t (map_one _) (by
    rw [map_one, map_one]
    exact ((QuotientGroup.eq_one_iff _).mpr ht).symm)

omit [Algebra F New.Ω] [Algebra L₁ New.Ω] [IsScalarTower F L₁ New.Ω] in
private lemma unitOfValOne_localNormAt_spec (hw₁ : w₁.below F = v) (hw₁_q : w₁.q = v.q)
    (u₁ : (New.LocInt w₁)ˣ) :
    let y₁ := Units.map (New.LocInt w₁).subtype.toMonoidHom u₁
    let u := unitOfValOne (localNormAt hw₁ y₁)
      ((v_localNormAt hw₁ hw₁_q y₁).trans (locInt_unit_val_eq_one u₁))
    Units.map (New.LocInt v).subtype.toMonoidHom u = localNormAt hw₁ y₁ ∧
      localUnitChar ω v u = localUnitChar (ω.comp (Units.map (New.adeleNorm F L₁))) w₁ u₁ := by
  intro y₁ u
  have hnorm : Units.map (New.LocInt v).subtype.toMonoidHom u = localNormAt hw₁ y₁ := Units.ext rfl
  refine ⟨hnorm, ?_⟩
  change ω (New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u)) =
    ω ((New.locIdele w₁ y₁).map (New.adeleNorm F L₁))
  rw [hnorm, locIdele_localNormAt hw₁ y₁]

/-- **Restriction**: an ordinary line of `ρ` at `x = N x₁` is an ordinary line of `ρ|_{L₁}` at
`x₁` (for the pulled-back character `ω ∘ N`). -/
theorem IsUniformizerOrdinaryLine.restrict (hw₁ : w₁.below F = v) (hw₁_q : w₁.q = v.q)
    (hx₁ : localNormAt hw₁ x₁ = x) (hAw₁ : New.IsPlaceOver A w₁)
    (hV : IsUniformizerOrdinaryLine ρ ω α_v (v := v) A x V) :
    IsUniformizerOrdinaryLine
      (ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp (galoisFixingEquiv F L₁).toMonoidHom))
      (ω.comp (Units.map (New.adeleNorm F L₁))) α_v (v := w₁) A x₁ V := by
  rcases hV with ⟨hfin, η, hη_act, hη_x, hη_ker⟩
  refine ⟨hfin, η.comp (decompIncl F L₁ A), ?_, ?_, ?_⟩
  · intro h y hy
    rw [dualDecompRepK_comp_eq]
    exact hη_act (decompIncl F L₁ A h) y hy
  · intro s hs
    exact hη_x (decompIncl F L₁ A s) (hx₁ ▸ localArtin_localNormAt_decompIncl hw₁ hAw₁ x₁ s hs)
  · intro u₁ g₁ hu₁ hg₁
    obtain ⟨hnorm, hchar⟩ := unitOfValOne_localNormAt_spec (ω := ω) hw₁ hw₁_q u₁
    exact hη_ker _ (decompIncl F L₁ A g₁) (hchar.trans hu₁)
      (hnorm ▸ localArtin_localNormAt_decompIncl hw₁ hAw₁ _ g₁ hg₁)

/-- **Conjugation**: for Galois `L₁ / F` and `g ∈ D_F(A)`, the translate `g • V₁` of an ordinary
line `V₁` of `ρ|_{L₁}` at `x₁` is again an ordinary line of `ρ|_{L₁}` at `x₁`. -/
theorem IsUniformizerOrdinaryLine.conj_restrict [IsGalois F L₁] (hw₁ : w₁.below F = v)
    (hw₁_q : w₁.q = v.q) (hAw₁ : New.IsPlaceOver A w₁) (g : New.decompGroup Gal(New.Ω/F) A)
    (hV : IsUniformizerOrdinaryLine
      (ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp (galoisFixingEquiv F L₁).toMonoidHom))
      (ω.comp (Units.map (New.adeleNorm F L₁))) α_v (v := w₁) A x₁ V) :
    IsUniformizerOrdinaryLine
      (ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp (galoisFixingEquiv F L₁).toMonoidHom))
      (ω.comp (Units.map (New.adeleNorm F L₁))) α_v (v := w₁) A x₁
      (V.map (Matrix.mulVecLin
        (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O')))) := by
  classical
  rcases hV with ⟨hfin, η, hη_act, hη_x, hη_ker⟩
  have hnorm : (decompIncl F L₁ A).range.Normal := (decompIncl_properties A).2.1
  have hconj_mem (h : New.decompGroup Gal(New.Ω/L₁) A) :
      ∃ h', decompIncl F L₁ A h' = g⁻¹ * decompIncl F L₁ A h * g := by
    simpa using hnorm.conj_mem (decompIncl F L₁ A h) ⟨h, rfl⟩ g⁻¹
  let conjHom : New.decompGroup Gal(New.Ω/L₁) A →* New.decompGroup Gal(New.Ω/L₁) A :=
    { toFun := fun h ↦ (hconj_mem h).choose
      map_one' := decompIncl_injective A (by
        have h1 : decompIncl F L₁ A (hconj_mem 1).choose = g⁻¹ * decompIncl F L₁ A 1 * g :=
          (hconj_mem 1).choose_spec
        rw [h1, map_one]; group)
      map_mul' := fun a b ↦ decompIncl_injective A (by
        have hab : decompIncl F L₁ A (hconj_mem (a * b)).choose =
            g⁻¹ * decompIncl F L₁ A (a * b) * g := (hconj_mem (a * b)).choose_spec
        have ha : decompIncl F L₁ A (hconj_mem a).choose = g⁻¹ * decompIncl F L₁ A a * g :=
          (hconj_mem a).choose_spec
        have hb : decompIncl F L₁ A (hconj_mem b).choose = g⁻¹ * decompIncl F L₁ A b * g :=
          (hconj_mem b).choose_spec
        change decompIncl F L₁ A (hconj_mem (a * b)).choose =
          decompIncl F L₁ A ((hconj_mem a).choose * (hconj_mem b).choose)
        rw [hab, map_mul, map_mul, ha, hb]; group) }
  have hconj_spec (h : New.decompGroup Gal(New.Ω/L₁) A) :
      decompIncl F L₁ A (conjHom h) = g⁻¹ * decompIncl F L₁ A h * g :=
    (hconj_mem h).choose_spec
  let M : Matrix (Fin 2) (Fin 2) (FractionRing O') :=
    (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O'))
  have hT_inj : Function.Injective (Matrix.mulVecLin M) := fun a b hab ↦ by
    have hmul : (dualDecompRepK ρ A g⁻¹ : Matrix (Fin 2) (Fin 2) (FractionRing O')) * M = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have h1 : (dualDecompRepK ρ A g⁻¹ : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ (M *ᵥ a) =
        (dualDecompRepK ρ A g⁻¹ : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ (M *ᵥ b) :=
      congrArg _ hab
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
  refine ⟨(Submodule.equivMapOfInjective (Matrix.mulVecLin M) hT_inj V).symm.finrank_eq.trans hfin,
    η.comp conjHom, ?_, ?_, ?_⟩
  · rintro h z ⟨y, hy, rfl⟩
    have hmat : (dualDecompRepK ρ A (decompIncl F L₁ A h) :
          Matrix (Fin 2) (Fin 2) (FractionRing O')) * M =
        M * (dualDecompRepK ρ A (decompIncl F L₁ A (conjHom h)) :
          Matrix (Fin 2) (Fin 2) (FractionRing O')) := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, hconj_spec h]; congr 2; group
    dsimp only [Matrix.mulVecLin_apply, MonoidHom.comp_apply]
    rw [dualDecompRepK_comp_eq, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec,
      ← dualDecompRepK_comp_eq, hη_act (conjHom h) y hy, Matrix.mulVec_smul]
  · intro s₁ hs₁
    obtain ⟨y', h', hh'_eq, hy', hnorm'⟩ := exists_localArtin_conj hw₁ hAw₁ g⁻¹ x₁ s₁ hs₁
    have hh'_conj : h' = conjHom s₁ :=
      decompIncl_injective A (by rw [hconj_spec s₁, hh'_eq, inv_inv])
    let z : (New.LocField w₁)ˣ := y' * x₁⁻¹
    have hz_norm : localNormAt hw₁ z = 1 := by
      rw [map_mul, map_inv, hnorm', mul_inv_cancel]
    have hz_val : Valued.v z.val = 1 := by
      rw [← v_localNormAt hw₁ hw₁_q z, hz_norm, Units.val_one, map_one]
    let u := unitOfValOne z hz_val
    have hu_map : Units.map (New.LocInt w₁).subtype.toMonoidHom u = z := Units.ext rfl
    have hu_char : localUnitChar (ω.comp (Units.map (New.adeleNorm F L₁))) w₁ u = 1 := by
      change ω ((New.locIdele w₁ (Units.map (New.LocInt w₁).subtype.toMonoidHom u)).map
        (New.adeleNorm F L₁)) = 1
      rw [hu_map, ← locIdele_localNormAt hw₁ z, hz_norm, map_one, map_one]
    obtain ⟨g_u, hg_u⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/L₁) A w₁ z)
    have hη_gu : η g_u = 1 := hη_ker u g_u hu_char (hu_map ▸ hg_u.symm)
    have hq_eq : (conjHom s₁ : TopologicalAbelianization (New.decompGroup Gal(New.Ω/L₁) A)) =
        (g_u * s₁ : New.decompGroup Gal(New.Ω/L₁) A) := by
      have hz_mul : y' = z * x₁ := by simp [z]
      rw [← hh'_conj, ← hy', hz_mul, map_mul, hs₁, ← hg_u, QuotientGroup.mk_mul]
    have hcomm : conjHom s₁ * (g_u * s₁)⁻¹ ∈
        (commutator (New.decompGroup Gal(New.Ω/L₁) A)).topologicalClosure := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq_eq,
        mul_inv_cancel]
    have hη_eq : η (conjHom s₁) = η (g_u * s₁) := by
      have h1 := eq_one_of_mem_closure_commutator hη_ker hcomm
      rwa [map_mul, map_inv, mul_inv_eq_one] at h1
    change (η (conjHom s₁) : FractionRing O') = _
    rw [hη_eq, map_mul, hη_gu, one_mul]
    exact hη_x s₁ hs₁
  · intro u₁ h hu₁ hh
    let y₁ := Units.map (New.LocInt w₁).subtype.toMonoidHom u₁
    obtain ⟨y', h', hh'_eq, hy', hnorm'⟩ := exists_localArtin_conj hw₁ hAw₁ g⁻¹ y₁ h hh
    have hh'_conj : h' = conjHom h :=
      decompIncl_injective A (by rw [hconj_spec h, hh'_eq, inv_inv])
    have hy'_val : Valued.v y'.val = 1 := by
      rw [← v_localNormAt hw₁ hw₁_q y', hnorm', v_localNormAt hw₁ hw₁_q y₁, locInt_unit_val_eq_one u₁]
    let u' := unitOfValOne y' hy'_val
    have hu'_map : Units.map (New.LocInt w₁).subtype.toMonoidHom u' = y' := Units.ext rfl
    have hu'_char : localUnitChar (ω.comp (Units.map (New.adeleNorm F L₁))) w₁ u' = 1 := by
      rw [← hu₁]
      change ω ((New.locIdele w₁ (Units.map (New.LocInt w₁).subtype.toMonoidHom u')).map
        (New.adeleNorm F L₁)) =
        ω ((New.locIdele w₁ y₁).map (New.adeleNorm F L₁))
      rw [hu'_map, ← locIdele_localNormAt hw₁ y', ← locIdele_localNormAt hw₁ y₁, hnorm']
    change η (conjHom h) = 1
    rw [← hh'_conj]
    exact hη_ker u' h' hu'_char (hu'_map ▸ hy')

/-- **Descent**: for Galois `L₁ / F` with `ker (localUnitChar ω v) ≤ range N`, a `D_F(A)`-stable
ordinary line of `ρ|_{L₁}` at `x₁` is an ordinary line of `ρ` at `x = N x₁`. -/
theorem IsUniformizerOrdinaryLine.descend [IsGalois F L₁] (hw₁ : w₁.below F = v)
    (hw₁_q : w₁.q = v.q)
    (hker_norm : ∀ u : (New.LocInt v)ˣ, localUnitChar ω v u = 1 →
      Units.map (New.LocInt v).subtype.toMonoidHom u ∈ (localNormAt hw₁).range)
    (hx₁ : localNormAt hw₁ x₁ = x) (hAw₁ : New.IsPlaceOver A w₁)
    (hV : IsUniformizerOrdinaryLine
      (ρ.comp ((galoisFixingSubgroup F L₁).subtype.comp (galoisFixingEquiv F L₁).toMonoidHom))
      (ω.comp (Units.map (New.adeleNorm F L₁))) α_v (v := w₁) A x₁ V)
    (hstab : ∀ g : New.decompGroup Gal(New.Ω/F) A, ∀ y ∈ V,
      (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y ∈ V) :
    IsUniformizerOrdinaryLine ρ ω α_v (v := v) A x V := by
  rcases hV with ⟨hfin, η₁, hη₁_act, hη₁_x, hη₁_ker⟩
  obtain ⟨η, hη_act⟩ := exists_char_of_stable_line (dualDecompRepK ρ A) V hfin hstab
  have hne : V ≠ ⊥ := fun h ↦ by rw [h] at hfin; simp at hfin
  obtain ⟨y₀, hy₀V, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hη_eq (h : New.decompGroup Gal(New.Ω/L₁) A) : η (decompIncl F L₁ A h) = η₁ h := by
    apply Units.ext
    apply smul_left_injective (FractionRing O') hy₀0
    dsimp only
    rw [← hη_act (decompIncl F L₁ A h) y₀ hy₀V, ← dualDecompRepK_comp_eq, hη₁_act h y₀ hy₀V]
  have isClosed_decomp {k : Type} [Field k] [NumberField k] [Algebra k New.Ω] :
      IsClosed (New.decompGroup Gal(New.Ω/k) A : Set Gal(New.Ω/k)) := by
    rw [show (New.decompGroup Gal(New.Ω/k) A : Set Gal(New.Ω/k)) =
        ⋂ z : New.Ω, {g : Gal(New.Ω/k) | g • z ∈ A ↔ z ∈ A} by
      ext g
      simpa only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe] using
        New.mem_decompGroup_iff (Γ := Gal(New.Ω/k)) (A := A)]
    exact isClosed_iInter fun z ↦ New.isClosed_setOf_smul z (fun w ↦ w ∈ A ↔ z ∈ A)
  have : CompactSpace (New.decompGroup Gal(New.Ω/F) A) :=
    isCompact_iff_compactSpace.mp (isClosed_decomp (k := F)).isCompact
  have : CompactSpace (New.decompGroup Gal(New.Ω/L₁) A) :=
    isCompact_iff_compactSpace.mp (isClosed_decomp (k := L₁)).isCompact
  obtain ⟨hφ_cont, hφ_norm, hφ_fin⟩ := decompIncl_properties (F := F) (L₁ := L₁) A
  have hη_comm : ∀ t ∈ (commutator (New.decompGroup Gal(New.Ω/F) A)).topologicalClosure, η t = 1 :=
    map_eq_one_of_mem_closure_commutator (decompIncl F L₁ A) hφ_cont hφ_norm hφ_fin η
      fun t ht ↦ (hη_eq t).trans (eq_one_of_mem_closure_commutator hη₁_ker ht)
  refine ⟨hfin, η, hη_act, ?_, ?_⟩
  · intro s hs
    obtain ⟨s₁, hs₁⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/L₁) A w₁ x₁)
    have hcomm : s * (decompIncl F L₁ A s₁)⁻¹ ∈
        (commutator (New.decompGroup Gal(New.Ω/F) A)).topologicalClosure := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        ← hs, ← hx₁, localArtin_localNormAt_decompIncl hw₁ hAw₁ x₁ s₁ hs₁.symm, mul_inv_cancel]
    have hη_s : η s = η (decompIncl F L₁ A s₁) := by
      have h1 := hη_comm _ hcomm
      rwa [map_mul, map_inv, mul_inv_eq_one] at h1
    rw [hη_s, hη_eq s₁]
    exact hη₁_x s₁ hs₁.symm
  · intro u g hu hg
    obtain ⟨y₁, hy₁⟩ := hker_norm u hu
    have hy₁_val : Valued.v y₁.val = 1 := by
      rw [← v_localNormAt hw₁ hw₁_q y₁, hy₁, locInt_unit_val_eq_one u]
    let u₁ := unitOfValOne y₁ hy₁_val
    have hu₁_map : Units.map (New.LocInt w₁).subtype.toMonoidHom u₁ = y₁ := Units.ext rfl
    have hu₁_char : localUnitChar (ω.comp (Units.map (New.adeleNorm F L₁))) w₁ u₁ = 1 := by
      rw [← hu]
      change ω ((New.locIdele w₁ (Units.map (New.LocInt w₁).subtype.toMonoidHom u₁)).map
        (New.adeleNorm F L₁)) = ω (New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u))
      rw [hu₁_map, ← locIdele_localNormAt hw₁ y₁, hy₁]
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/L₁) A w₁ y₁)
    have hη₁_g₁ : η₁ g₁ = 1 := hη₁_ker u₁ g₁ hu₁_char (hu₁_map ▸ hg₁.symm)
    have hcomm : g * (decompIncl F L₁ A g₁)⁻¹ ∈
        (commutator (New.decompGroup Gal(New.Ω/F) A)).topologicalClosure := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        ← hg, ← hy₁, localArtin_localNormAt_decompIncl hw₁ hAw₁ y₁ g₁ hg₁.symm, mul_inv_cancel]
    have hη_g : η g = η (decompIncl F L₁ A g₁) := by
      have h1 := hη_comm _ hcomm
      rwa [map_mul, map_inv, mul_inv_eq_one] at h1
    rw [hη_g, hη_eq g₁, hη₁_g₁]

end UniformizerStepLine

end Lib.HilbertGalois.BaseChange
