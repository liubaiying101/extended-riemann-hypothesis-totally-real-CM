module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.Carayol.UniquePlaceBaseChangeGlue
import Lib.ClassField.Local.ArtinMap
import Lib.ClassField.Places.LocalFields
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Local Artin map: norm functoriality, conjugation and inertia

Class-field-theoretic helpers for the one-step uniformizer descent along `L₁ / F`:
1. `decompIncl`: the inclusion `D_{L₁}(A) →* D_F(A)` of decomposition groups; for Galois `L₁ / F`
   it is continuous with normal finite-index range (`decompIncl_properties`).
2. `localArtin_localNormAt_of_equivariant`: `New.IsPlaceOver.isNormCompatible` restated with
   `localNormAt`, for an arbitrary `[Algebra k K]` (no scalar tower over `New.Ω` is required, so it
   also applies to the algebra structure on `L₁` over itself twisted by an `F`-automorphism).
3. `localArtin_localNormAt_decompIncl`: `Art_F (N y) = decompIncl (Art_{L₁} y)`.
4. `exists_localArtin_conj`: conjugation by `g ∈ D_F(A)` on symbols of `L₁`, preserving norms.
5. `mem_inertiaGroup_of_mem_closure_commutator`: `closure ⁅D_F, D_F⁆ ≤ I_F`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Lib.HilbertGalois.Carayol
open scoped NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section UniformizerStepArtin

/-- The inclusion `D_{L₁}(A) →* D_F(A)` of decomposition groups induced by
`Gal(New.Ω/L₁) ≃* quadFixingSubgroup F L₁ ≤ Gal(New.Ω/F)`. -/
def decompIncl (F L₁ : Type) [Field F] [Field L₁] [Algebra F L₁] [Algebra F New.Ω]
    [Algebra L₁ New.Ω] [IsScalarTower F L₁ New.Ω] (A : New.ClosurePlace) :
    New.decompGroup Gal(New.Ω/L₁) A →* New.decompGroup Gal(New.Ω/F) A :=
  (((quadFixingSubgroup F L₁).subtype.comp (quadFixingEquiv F L₁).toMonoidHom).comp
    (New.decompGroup Gal(New.Ω/L₁) A).subtype).codRestrict _ fun h ↦
      New.mem_decompGroup_iff.mpr fun z ↦ New.mem_decompGroup_iff.mp h.2 z

/-- **Norm compatibility of the local Artin map** in `localNormAt` form, for any `[Algebra k K]`,
any `j : New.Ω →+* New.Ω` extending `k → K` and any `ψ` with `j (ψ g • x) = g • j x`. -/
theorem localArtin_localNormAt_of_equivariant {k K : Type} [Field k] [NumberField k]
    [Algebra k New.Ω] [Field K] [NumberField K] [Algebra K New.Ω] [Algebra k K]
    (ψ : Gal(New.Ω/K) →* Gal(New.Ω/k)) (j : New.Ω →+* New.Ω)
    (hψ : ∀ (g : Gal(New.Ω/K)) (x : New.Ω), j (ψ g • x) = g • j x)
    (hj : ∀ x : k, j (algebraMap k New.Ω x) = algebraMap K New.Ω (algebraMap k K x))
    {A B : New.ClosurePlace} (hB : A.comap j = B) {w : New.FinPlace K} {u : New.FinPlace k}
    (hu : w.below k = u) (hA : New.IsPlaceOver A w) (y : (New.LocField w)ˣ)
    (h : New.decompGroup Gal(New.Ω/K) A) (hy : New.localArtin Gal(New.Ω/K) A w y = h)
    (h' : New.decompGroup Gal(New.Ω/k) B) (hh' : h'.1 = ψ h.1) :
    New.localArtin Gal(New.Ω/k) B u (localNormAt hu y) = h' := by
  subst hu; subst hB
  exact ((hA.isNormCompatible ψ j hψ hj).localArtin_localNorm hy).trans
    (congrArg (fun x : New.decompGroup Gal(New.Ω/k) (A.comap j) ↦
      (x : TopologicalAbelianization (New.decompGroup Gal(New.Ω/k) (A.comap j))))
      (Subtype.ext hh'.symm))

/-- Transitivity of `localNormAt` along a tower `F ⊆ k ⊆ K` of number fields. -/
theorem localNormAt_trans {F k K : Type} [Field F] [NumberField F] [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra F k] [Algebra k K] [Algebra F K] [IsScalarTower F k K]
    {v : New.FinPlace F} {u : New.FinPlace k} {w : New.FinPlace K} (hu : u.below F = v)
    (hw : w.below k = u) (hwF : w.below F = v) (y : (New.LocField w)ˣ) :
    localNormAt hwF y = localNormAt hu (localNormAt hw y) := by
  have h_locIdele {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
      {a : New.FinPlace A} {b : New.FinPlace B} (hab : b.below A = a) (z : (New.LocField b)ˣ) :
      New.locIdele a (localNormAt hab z) = (New.locIdele b z).map (New.adeleNorm A B) := by
    cases hab; exact (New.adeleNorm_locIdele b z).symm
  have hadele : ∀ z : New.𝔸f K, New.adeleNorm F K z = New.adeleNorm F k (New.adeleNorm k K z) :=
    New.denseRange_algebraMap_finAdele.eq
      (fun x : K ↦ by simp [New.adeleNorm_algebraMap, Algebra.norm_norm])
      (New.continuous_adeleNorm F K)
      ((New.continuous_adeleNorm F k).comp (New.continuous_adeleNorm k K))
  apply (New.ideleAt_locIdele v _).symm.trans
  rw [← New.ideleAt_locIdele v (localNormAt hu (localNormAt hw y))]
  congr 1
  rw [h_locIdele hwF, h_locIdele hu, h_locIdele hw]
  exact Units.ext (hadele _)

variable {F L₁ : Type} [Field F] [NumberField F] [Algebra F New.Ω]
  [Field L₁] [NumberField L₁] [Algebra F L₁] [Algebra L₁ New.Ω] [IsScalarTower F L₁ New.Ω]
  {v : New.FinPlace F} {w₁ : New.FinPlace L₁} {A : New.ClosurePlace}

/-- For Galois `L₁ / F`, the subgroup of `Gal(New.Ω/F)` fixing `L₁` is normal. -/
theorem quadFixingSubgroup_normal [IsGalois F L₁] : (quadFixingSubgroup F L₁).Normal := by
  have _ := ‹NumberField F›
  have _ := ‹NumberField L₁›
  refine ⟨fun n hn g x ↦ ?_⟩
  have hg : g⁻¹ (algebraMap L₁ New.Ω x) = algebraMap L₁ New.Ω ((g⁻¹.restrictNormal L₁) x) :=
    (AlgEquiv.restrictNormal_commutes g⁻¹ L₁ x).symm
  change g (n (g⁻¹ (algebraMap L₁ New.Ω x))) = algebraMap L₁ New.Ω x
  rw [hg, hn ((g⁻¹.restrictNormal L₁) x), ← hg]
  change (g * g⁻¹) (algebraMap L₁ New.Ω x) = algebraMap L₁ New.Ω x
  simp

/-- For Galois `L₁ / F`, `decompIncl` is continuous with normal finite-index range in `D_F(A)`. -/
theorem decompIncl_properties [IsGalois F L₁] (A : New.ClosurePlace) :
    Continuous (decompIncl F L₁ A) ∧ (decompIncl F L₁ A).range.Normal ∧
      (decompIncl F L₁ A).range.FiniteIndex := by
  let incl : Gal(New.Ω/L₁) →* Gal(New.Ω/F) :=
    (quadFixingSubgroup F L₁).subtype.comp (quadFixingEquiv F L₁).toMonoidHom
  have h_cont_incl : Continuous incl :=
    New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl
  have h_cont : Continuous (decompIncl F L₁ A) :=
    continuous_induced_rng.mpr (h_cont_incl.comp continuous_subtypeVal)
  have h_range : (decompIncl F L₁ A).range =
      (quadFixingSubgroup F L₁).subgroupOf (New.decompGroup Gal(New.Ω/F) A) := by
    ext g
    refine ⟨?_, fun hg ↦ ⟨⟨(quadFixingEquiv F L₁).symm ⟨g.1, hg⟩,
      New.mem_decompGroup_iff.mpr fun z ↦ New.mem_decompGroup_iff.mp g.2 z⟩, Subtype.ext rfl⟩⟩
    rintro ⟨h, rfl⟩
    exact ((quadFixingEquiv F L₁) h.1).2
  have h_norm : (decompIncl F L₁ A).range.Normal := by
    rw [h_range]
    have := quadFixingSubgroup_normal (F := F) (L₁ := L₁)
    infer_instance
  have : Module.Finite F L₁ := Module.Finite.of_restrictScalars_finite ℚ F L₁
  have h_open_quad : (quadFixingSubgroup F L₁).IsOpen := by
    have hr : incl.range = quadFixingSubgroup F L₁ := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (quadFixingEquiv F L₁).surjective,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hr ▸ (New.isOpenEmbedding_galois_restrict incl fun _ _ ↦ rfl).isOpen_range
  have h_open_range : (decompIncl F L₁ A).range.IsOpen := by
    rw [h_range]
    exact h_open_quad.preimage continuous_subtypeVal
  exact ⟨h_cont, h_norm, ⟨(Subgroup.quotient_finite_of_isOpen _ h_open_range).card_pos.ne'⟩⟩

/-- **Functoriality of the local Artin map under `L₁ / F`**:
`Art_F (N_{L₁/F} y) = decompIncl (Art_{L₁} y)`. -/
theorem localArtin_localNormAt_decompIncl (hw₁ : w₁.below F = v) (hAw₁ : New.IsPlaceOver A w₁)
    (y : (New.LocField w₁)ˣ) (h : New.decompGroup Gal(New.Ω/L₁) A)
    (hy : New.localArtin Gal(New.Ω/L₁) A w₁ y = h) :
    New.localArtin Gal(New.Ω/F) A v (localNormAt hw₁ y) = decompIncl F L₁ A h :=
  localArtin_localNormAt_of_equivariant
    ((quadFixingSubgroup F L₁).subtype.comp (quadFixingEquiv F L₁).toMonoidHom)
    (RingHom.id New.Ω) (fun _ _ ↦ rfl) (fun x ↦ IsScalarTower.algebraMap_apply F L₁ New.Ω x)
    (SetLike.ext fun _ ↦ Iff.rfl) hw₁ hAw₁ y h hy (decompIncl F L₁ A h) rfl

/-- **Conjugation on local Artin symbols**: for Galois `L₁ / F`, `g ∈ D_F(A)` and a symbol
`Art_{L₁} y = [h]`, the conjugate `g h g⁻¹ ∈ D_{L₁}(A)` is the symbol of some `y'` (the image of
`y` under the automorphism of the completion induced by `g`) with the same norm to `F_v`. -/
theorem exists_localArtin_conj [IsGalois F L₁] (hw₁ : w₁.below F = v)
    (hAw₁ : New.IsPlaceOver A w₁) (g : New.decompGroup Gal(New.Ω/F) A)
    (y : (New.LocField w₁)ˣ) (h : New.decompGroup Gal(New.Ω/L₁) A)
    (hy : New.localArtin Gal(New.Ω/L₁) A w₁ y = h) :
    ∃ (y' : (New.LocField w₁)ˣ) (h' : New.decompGroup Gal(New.Ω/L₁) A),
      decompIncl F L₁ A h' = g * decompIncl F L₁ A h * g⁻¹ ∧
      New.localArtin Gal(New.Ω/L₁) A w₁ y' = h' ∧ localNormAt hw₁ y' = localNormAt hw₁ y := by
  let φ_equiv : L₁ ≃ₐ[F] L₁ := g.1⁻¹.restrictNormal L₁
  let φ : L₁ →+* L₁ := φ_equiv.toRingHom
  let j : New.Ω →+* New.Ω := g.1⁻¹.toRingHom
  have hB : A.comap j = A := by
    ext x
    exact New.mem_decompGroup_iff.mp (inv_mem g.2) x
  have hj : ∀ x : L₁, j (algebraMap L₁ New.Ω x) = algebraMap L₁ New.Ω (φ x) := fun x ↦
    (AlgEquiv.restrictNormal_commutes g.1⁻¹ L₁ x).symm
  have hu : @New.FinPlace.below L₁ _ L₁ _ φ.toAlgebra w₁ = w₁ := by
    refine HeightOneSpectrum.ext (Ideal.ext fun a ↦ ?_)
    change a ∈ (w₁.comap φ).asIdeal ↔ a ∈ w₁.asIdeal
    rw [New.FinPlace.mem_comap, ← hAw₁, ← hAw₁]
    change A.valuation (algebraMap L₁ New.Ω (φ (a : L₁))) < 1 ↔
      A.valuation (algebraMap L₁ New.Ω (a : L₁)) < 1
    rw [← hj, ← New.comap_apply_lt_one_iff (A' := A) (j := j), hB]
  have h_quad_norm : (quadFixingSubgroup F L₁).Normal := quadFixingSubgroup_normal
  let ψ : Gal(New.Ω/L₁) →* Gal(New.Ω/L₁) :=
    { toFun := fun γ ↦ (quadFixingEquiv F L₁).symm
        ⟨g.1 * (quadFixingEquiv F L₁ γ).1 * g.1⁻¹,
          h_quad_norm.conj_mem _ ((quadFixingEquiv F L₁ γ).2) g.1⟩
      map_one' := by
        ext x
        change (g.1 * 1 * g.1⁻¹) x = x
        simp
      map_mul' := fun γ₁ γ₂ ↦ by
        ext x
        change (g.1 * ((quadFixingEquiv F L₁ (γ₁ * γ₂)).1) * g.1⁻¹) x =
          (g.1 * (quadFixingEquiv F L₁ γ₁).1 * g.1⁻¹)
            ((g.1 * (quadFixingEquiv F L₁ γ₂).1 * g.1⁻¹) x)
        simp only [map_mul, Subgroup.coe_mul, AlgEquiv.mul_apply, mul_assoc]
        change g.1 ((quadFixingEquiv F L₁ γ₁).1 ((quadFixingEquiv F L₁ γ₂).1 (g.1⁻¹ x))) =
          g.1 ((quadFixingEquiv F L₁ γ₁).1 ((g.1⁻¹ * g.1)
            ((quadFixingEquiv F L₁ γ₂).1 (g.1⁻¹ x))))
        simp }
  have hψ : ∀ (γ : Gal(New.Ω/L₁)) (x : New.Ω), j (ψ γ • x) = γ • j x := fun γ x ↦ by
    change (g.1⁻¹ * g.1) ((quadFixingEquiv F L₁ γ).1 (g.1⁻¹ x)) = γ (g.1⁻¹ x)
    simp; rfl
  let h' : New.decompGroup Gal(New.Ω/L₁) A :=
    ⟨ψ h.1, New.mem_decompGroup_iff.mpr fun z ↦
      New.mem_decompGroup_iff.mp (mul_mem (mul_mem g.2 (decompIncl F L₁ A h).2) (inv_mem g.2)) z⟩
  let y' : (New.LocField w₁)ˣ := @localNormAt L₁ L₁ _ _ _ _ φ.toAlgebra w₁ w₁ hu y
  have h_art := @localArtin_localNormAt_of_equivariant L₁ L₁ _ _ _ _ _ _ φ.toAlgebra
    ψ j hψ hj A A hB w₁ w₁ hu hAw₁ y h hy h' rfl
  have h_tower := @IsScalarTower.of_algebraMap_eq' F L₁ L₁ _ _ _ _ φ.toAlgebra _
    (RingHom.ext fun a ↦ (φ_equiv.commutes a).symm)
  have h_norm := @localNormAt_trans F L₁ L₁ _ _ _ _ _ _ _ φ.toAlgebra _ h_tower v w₁ w₁ hw₁ hu hw₁ y
  exact ⟨y', h', Subtype.ext rfl, h_art, h_norm.symm⟩

/-- The closure of the commutator subgroup of the decomposition group lies in the inertia group
(`D_F(A) / I_F(A)` is topologically generated by a Frobenius, and `I_F(A)` is closed). -/
theorem mem_inertiaGroup_of_mem_closure_commutator (hA : New.IsPlaceOver A v)
    {t : New.decompGroup Gal(New.Ω/F) A}
    (ht : t ∈ (commutator (New.decompGroup Gal(New.Ω/F) A)).topologicalClosure) :
    t.1 ∈ New.inertiaGroup Gal(New.Ω/F) A := by
  let D := New.decompGroup Gal(New.Ω/F) A
  let I_D : Subgroup D := (New.inertiaGroup Gal(New.Ω/F) A).comap D.subtype
  have hI_closed : IsClosed (I_D : Set D) := New.isClosed_inertiaGroup.preimage continuous_subtypeVal
  have hI_norm : I_D.Normal := ⟨fun n hn g ↦ New.conj_mem_inertiaGroup_of_mem_decompGroup g.2 hn⟩
  let _ := hA.isLocalGalois_decompGroup Gal(New.Ω/F)
  obtain ⟨φ_val, hφ⟩ := hA.exists_isFrob Gal(New.Ω/F)
  let φ : D := ⟨φ_val, hφ.1⟩
  have hφ' : New.IsFrob A (New.residueCard (New.fixedFieldOf D) A) φ := by
    rwa [hA.residueCard_fixedFieldOf_decompGroup Gal(New.Ω/F)]
  have h_dense := New.IsLocalGalois.denseRange_frob_pow_mul_inertia (Γ := D) hφ'
  let π := QuotientGroup.mk' I_D
  have h_comm_dense : ∀ (p₁ p₂ : ℕ × New.inertiaGroup D A),
      (φ ^ p₁.1 * (p₁.2 : D)) * (φ ^ p₂.1 * (p₂.2 : D)) *
        (φ ^ p₁.1 * (p₁.2 : D))⁻¹ * (φ ^ p₂.1 * (p₂.2 : D))⁻¹ ∈ I_D := fun p₁ p₂ ↦ by
    rw [← QuotientGroup.eq_one_iff]
    change π ((φ ^ p₁.1 * (p₁.2 : D)) * (φ ^ p₂.1 * (p₂.2 : D)) *
      (φ ^ p₁.1 * (p₁.2 : D))⁻¹ * (φ ^ p₂.1 * (p₂.2 : D))⁻¹) = 1
    have h1 : π (p₁.2 : D) = 1 := (QuotientGroup.eq_one_iff _).2 p₁.2.2
    have h2 : π (p₂.2 : D) = 1 := (QuotientGroup.eq_one_iff _).2 p₂.2.2
    simp only [map_mul, map_inv, map_pow, h1, h2, mul_one]
    have hc : π φ ^ p₁.1 * π φ ^ p₂.1 = π φ ^ p₂.1 * π φ ^ p₁.1 :=
      (Commute.refl (π φ)).pow_pow p₁.1 p₂.1
    rw [hc]; simp
  have h_comm_right : ∀ (p₁ : ℕ × New.inertiaGroup D A) (y : D),
      (φ ^ p₁.1 * (p₁.2 : D)) * y * (φ ^ p₁.1 * (p₁.2 : D))⁻¹ * y⁻¹ ∈ I_D := fun p₁ ↦
    isClosed_property h_dense (hI_closed.preimage (by fun_prop)) (h_comm_dense p₁)
  have h_comm_all : ∀ x y : D, x * y * x⁻¹ * y⁻¹ ∈ I_D := fun x y ↦ by
    have h_cl : IsClosed {x : D | x * y * x⁻¹ * y⁻¹ ∈ I_D} := hI_closed.preimage (by fun_prop)
    exact isClosed_property h_dense h_cl (fun p₁ ↦ h_comm_right p₁ y) x
  have h_le : commutator D ≤ I_D := Subgroup.commutator_le.mpr fun x _ y _ ↦ h_comm_all x y
  exact hI_closed.closure_subset_iff.mpr h_le ht

end UniformizerStepArtin

end Lib.HilbertGalois.BaseChange
