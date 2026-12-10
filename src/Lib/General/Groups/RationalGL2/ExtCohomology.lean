module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.GL2DualityIsos
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
import Lib.General.Groups.RationalGL2.CohomologyBaseChange
import Lib.General.Groups.RationalGL2.LerayDegZero
import Lib.General.Groups.RationalGL2.LerayDegeneration
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Algebra.Field.ZMod

/-!
# `Ext` groups in `GL2Mod R`, good-filtration acyclicity, and the tilting module `T(2)`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section ExtComparison

variable (R : Type u) [CommRing R]

/-- `HasExt` witness on `GL2Mod R`, obtained from `EnoughInjectives`. -/
lemma hasExtGL2 : HasExt.{u} (GL2Mod R) :=
  hasExt_of_enoughInjectives.{u} (GL2Mod R)

/-- `Extⁿ_{GL₂}(X, Y)` for rational `GL₂`-modules over `R`. -/
noncomputable abbrev gl2Ext (X Y : GL2Mod R) (n : ℕ) : Type u :=
  have : HasExt.{u} (GL2Mod R) := hasExtGL2 R
  Abelian.Ext.{u} X Y n


private noncomputable def extTrivialZeroEquiv [HasExt.{u} (GL2Mod R)] (M : GL2Mod R) :
    Abelian.Ext.{u} (trivialGL2 R) M 0 ≃+ gl2Cohomology R M 0 :=
  Abelian.Ext.addEquiv₀.trans ((trivialHomEquivFixed R M).trans
    (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) M).symm.toLinearEquiv.toAddEquiv)

private lemma extTrivialZeroEquiv_naturality [HasExt.{u} (GL2Mod R)] {M N : GL2Mod R} (g : M ⟶ N)
    (x : Abelian.Ext.{u} (trivialGL2 R) M 0) :
    extTrivialZeroEquiv R N (x.comp (Abelian.Ext.mk₀ g) (add_zero 0)) =
      ((gl2CohomologyFunctor R 0).map g).hom (extTrivialZeroEquiv R M x) := by
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective (trivialGL2 R) M).2 x
  have h1 : Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ f) = f := Abelian.Ext.addEquiv₀.apply_symm_apply f
  have h2 : Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ (f ≫ g)) = f ≫ g := Abelian.Ext.addEquiv₀.apply_symm_apply (f ≫ g)
  dsimp [extTrivialZeroEquiv]; rw [Abelian.Ext.mk₀_comp_mk₀, h1, h2]
  refine (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) N).toLinearEquiv.injective ?_
  change (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) N).hom
      ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) N).inv (trivialHomEquivFixed R N (f ≫ g))) =
    (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) N).hom
      (((gl2CohomologyFunctor R 0).map g).hom
        ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) M).inv (trivialHomEquivFixed R M f)))
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  have hnat := congrArg (fun φ : gl2Cohomology R M 0 ⟶ _ ↦ φ.hom
      ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) M).inv (trivialHomEquivFixed R M f)))
    (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom (R := R) (H := OGL2 R) g)
  refine Eq.trans ?_ hnat.symm
  rw [ModuleCat.comp_apply]
  have hih : (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) M).hom
      ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) M).inv
        (trivialHomEquivFixed R M f)) = trivialHomEquivFixed R M f := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [hih]
  ext
  change g (f ((1 : R) : trivialGL2 R)) =
    (TauCeti.Comodule.Hom.fixedMap g (trivialHomEquivFixed R M f) : N)
  rw [TauCeti.Comodule.Hom.fixedMap_apply]
  rfl

/-- Identification `Extⁿ_{GL₂}(R, V) ≃+ Hⁿ(GL₂, V)` via `HochschildDerivedComparison`. -/
theorem gl2Ext_trivial_equiv_cohomology (V : GL2Mod R) (n : ℕ) :
    Nonempty (gl2Ext R (trivialGL2 R) V n ≃+ gl2Cohomology R V n) := by
  let _ : HasExt.{u} (GL2Mod R) := hasExtGL2 R
  change Nonempty (Abelian.Ext.{u} (trivialGL2 R) V n ≃+ gl2Cohomology R V n)
  induction n generalizing V with
  | zero => exact ⟨extTrivialZeroEquiv R V⟩
  | succ k ih =>
    let I := Injective.under V; let ι : V ⟶ I := Injective.ι V
    let S := ShortComplex.mk ι (Limits.cokernel.π ι) (Limits.cokernel.condition ι)
    have hS : S.ShortExact := ⟨ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel ι)⟩
    have hp₁ : Function.Surjective (hS.extClass.postcomp (trivialGL2 R) (rfl : k + 1 = k + 1)) :=
      fun x ↦ Abelian.Ext.covariant_sequence_exact₁ (trivialGL2 R) hS x (Abelian.Ext.eq_zero_of_injective _) rfl
    cases k with
    | zero =>
      let f₁ := (Abelian.Ext.mk₀ S.g).postcomp (trivialGL2 R) (add_zero 0)
      let p₁ := hS.extClass.postcomp (trivialGL2 R) (rfl : 0 + 1 = 1)
      let f₂ := ((gl2CohomologyFunctor R 0).map S.g).hom.toAddMonoidHom
      let p₂ := (TauCeti.Comodule.Cohomology.δ (R := R) (H := OGL2 R) hS 0 1 rfl).hom.toAddMonoidHom
      have hp₂ : Function.Surjective p₂ := (ModuleCat.epi_iff_surjective _).mp
        (TauCeti.Comodule.Cohomology.epi_δ_of_isZero hS 0 (isZero_cohomology_injective_succ R (OGL2 R) I 0))
      have hex₁ : ∀ b, p₁ b = 0 ↔ ∃ a, f₁ a = b := fun b ↦
        ⟨fun hb ↦ (ShortComplex.ab_exact_iff _).1 (Abelian.Ext.covariant_sequence_exact₃' (trivialGL2 R) hS 0 1 rfl) b hb,
          fun ⟨a, ha⟩ ↦ by rw [← ha]; change ((a.comp (Abelian.Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass rfl) = 0; simp⟩
      have hex₂ : ∀ b, p₂ b = 0 ↔ ∃ a, f₂ a = b := fun b ↦
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
          (TauCeti.Comodule.Cohomology.mapShortComplex₃_exact (R := R) (H := OGL2 R) hS rfl) b
      have hnat : ∀ a, extTrivialZeroEquiv R S.X₃ (f₁ a) = f₂ (extTrivialZeroEquiv R S.X₂ a) :=
        fun a ↦ extTrivialZeroEquiv_naturality R S.g a
      refine ⟨(QuotientAddGroup.quotientKerEquivOfSurjective p₁ hp₁).symm.trans
        ((QuotientAddGroup.congr p₁.ker p₂.ker (extTrivialZeroEquiv R S.X₃) (by
          ext b; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker]
          exact ⟨fun ⟨x, hx, hxb⟩ ↦ by obtain ⟨a, rfl⟩ := (hex₁ x).mp hx; exact (hex₂ _).mpr ⟨_, hxb ▸ (hnat a).symm⟩,
            fun hb ↦ by
              obtain ⟨a, ha⟩ := (hex₂ b).mp hb
              let a' : gl2Cohomology R S.X₂ 0 := a
              exact ⟨f₁ ((extTrivialZeroEquiv R S.X₂).symm a'), (hex₁ _).mpr ⟨_, rfl⟩,
                (hnat _).trans (by rw [AddEquiv.apply_symm_apply]; exact ha)⟩⟩)).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective p₂ hp₂))⟩
    | succ m =>
      have hinj₁ : Function.Injective (hS.extClass.postcomp (trivialGL2 R) (rfl : m + 1 + 1 = m + 2)) :=
        (injective_iff_map_eq_zero _).2 fun b hb ↦ by
          obtain ⟨a, ha⟩ := Abelian.Ext.covariant_sequence_exact₃ (trivialGL2 R) hS b rfl hb
          rw [← ha, Abelian.Ext.eq_zero_of_injective (X := trivialGL2 R) (I := I) a, Abelian.Ext.zero_comp]
      have := TauCeti.Comodule.Cohomology.isIso_δ_of_isZero (R := R) (H := OGL2 R) hS (m + 1)
        (isZero_cohomology_injective_succ R (OGL2 R) I m) (isZero_cohomology_injective_succ R (OGL2 R) I (m + 1))
      obtain ⟨eQ⟩ := ih S.X₃
      exact ⟨(AddEquiv.ofBijective _ ⟨hinj₁, hp₁⟩).symm.trans (eQ.trans
        (asIso (TauCeti.Comodule.Cohomology.δ (R := R) (H := OGL2 R) hS (m + 1) (m + 2) rfl)).toLinearEquiv.toAddEquiv)⟩


/-- For any finite projective `GL₂`-module `P`, `Extⁿ_{GL₂}(P, V) ≃+ Hⁿ(GL₂, V ⊗ P∨)` via
`(- ⊗ P) ⊣ (- ⊗ P∨)` and `Adjunction.extEquiv`. -/
theorem gl2Ext_equiv_cohomology_tensor_dual (P V : GL2Mod R)
    [Module.Finite R P] [Module.Projective R P] (n : ℕ) :
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) :=
      TauCeti.Comodule.dual R (OGL2 R) P
    Nonempty (gl2Ext R P V n ≃+
      gl2Cohomology R (tensorGL2 R V (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P))) n) := by
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
  let _ : HasExt.{u} (GL2Mod R) := hasExtGL2 R
  let eIso : P ≅ (tensorRightGL2 R P).obj (trivialGL2 R) := (tensorLidIso R P).symm
  let e₀ : gl2Ext R P V n ≃+ gl2Ext R ((tensorRightGL2 R P).obj (trivialGL2 R)) V n :=
    { toFun := fun x ↦ (Abelian.Ext.mk₀ eIso.inv).comp x (zero_add n)
      invFun := fun y ↦ (Abelian.Ext.mk₀ eIso.hom).comp y (zero_add n)
      left_inv := fun x ↦ by simp [← Abelian.Ext.comp_assoc_of_second_deg_zero]
      right_inv := fun y ↦ by simp [← Abelian.Ext.comp_assoc_of_second_deg_zero]
      map_add' := fun _ _ ↦ by simp }
  have : Module.Flat R P := Module.Flat.of_projective
  have : Module.Flat R (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P)) := Module.Flat.of_projective
  obtain ⟨e₁⟩ := gl2Ext_trivial_equiv_cohomology R (tensorGL2 R V (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P))) n
  exact ⟨e₀.trans ((tensorRightAdj R P).extEquiv.trans e₁)⟩


end ExtComparison

section GoodFiltrationAcyclicity

private lemma isZero_subsingleton {K : Type*} [Ring K] {M : ModuleCat K} (h : Limits.IsZero M) : Subsingleton M :=
  ⟨fun x y ↦ by
    have hid := (Limits.IsZero.iff_id_eq_zero _).1 h
    have hx : x = 0 := by simpa using LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 hid) x
    have hy : y = 0 := by simpa using LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 hid) y
    exact hx.trans hy.symm⟩

/-- Acyclicity of good-filtration modules (`BS2` L642, CPSvdK77 Cors (3.3)–(3.4)):
if `V` has a good filtration over `k`, then `Hⁱ(GL₂, V) = 0` for all `i > 0`. -/
theorem gl2Cohomology_isZero_of_hasGoodFiltration (k : Type u) [Field k]
    {V : GL2Mod k} (hV : HasGoodFiltration k V) {i : ℕ} (hi : 0 < i) :
    Limits.IsZero (gl2Cohomology k V i) := by
  induction hV with
  | zero h => exact (gl2CohomologyFunctor k i).map_isZero h
  | nabla a b hab e => exact (gl2Cohomology_nablaWeight_isZero_of_pos k hab hi).of_iso ((gl2CohomologyFunctor k i).mapIso e)
  | @ext _ S hS _ _ e ih₁ ih₃ =>
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (TauCeti.Comodule.Cohomology.mapShortComplex₂_exact (R := k) (H := OGL2 k) hS i)
    refine ((Limits.IsZero.iff_id_eq_zero _).2 (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))).of_iso
      ((gl2CohomologyFunctor k i).mapIso e)
    have h0 : ((TauCeti.Comodule.Cohomology.mapShortComplex₂ (R := k) (H := OGL2 k) S i).g) x = 0 :=
      @Subsingleton.elim _ (isZero_subsingleton ih₃) _ 0
    obtain ⟨y, hy⟩ := (hex x).1 h0
    have hy0 : y = 0 := @Subsingleton.elim _ (isZero_subsingleton ih₁) y 0
    rw [← hy, hy0, map_zero]; rfl


/-- `Hⁱ(GL₂, V) = 0` for `i > 0` on any good `ℤ`-module `V` (`BS2` L642). -/
theorem gl2Cohomology_subsingleton_of_isGoodIntModule {V : GL2Mod ℤ} (hV : IsGoodIntModule V)
    {i : ℕ} (hi : 0 < i) :
    Subsingleton (gl2Cohomology ℤ V i) := by
  rcases hV with ⟨_, ι, _, W, incl, hinj, hsum, hW⟩
  refine gl2Cohomology_subsingleton_of_isInternal V W incl hinj hsum i fun α ↦ ?_
  rcases hW α with ⟨hflat, hfin, halg⟩
  have := resBCohomology_isIso_of_flat ℤ (W α) i
  have : Module.Finite ℤ ((resB ℤ).obj (W α)) := hfin
  have : Module.Finite ℤ (borelCohomology ℤ ((resB ℤ).obj (W α)) i) := borelCohomology_finite_of_finite_int _ i
  have hfinC : Module.Finite ℤ (gl2Cohomology ℤ (W α) i) :=
    Module.Finite.equiv (asIso (resBCohomology ℤ (W α) i)).toLinearEquiv.symm
  have hfinC' : @Module.Finite ℤ (gl2Cohomology ℤ (W α) i) _ _ (AddCommGroup.toIntModule _) := by
    convert hfinC
    exact Subsingleton.elim _ _
  refine @subsingleton_of_forall_zmod_tensor_subsingleton (gl2Cohomology ℤ (W α) i) _ hfinC' fun p _ ↦ ?_
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨eBC⟩ := gl2Cohomology_flatBaseChange (R := ZMod p) k (gl2BaseChange (ZMod p) (W α)) i
  have hsub1 : Subsingleton (gl2Cohomology k (gl2BaseChange k (gl2BaseChange (ZMod p) (W α))) i) :=
    isZero_subsingleton ((gl2Cohomology_isZero_of_hasGoodFiltration k (halg k) hi).of_iso
      ((gl2CohomologyFunctor k i).mapIso (gl2BaseChangeTowerIso p (W α) k)))
  have hsub2 : Subsingleton (k ⊗[ZMod p] gl2Cohomology (ZMod p) (gl2BaseChange (ZMod p) (W α)) i) :=
    @Function.Injective.subsingleton _ _ _ eBC.toEquiv.injective hsub1
  have hsub3 : Subsingleton (gl2Cohomology (ZMod p) (gl2BaseChange (ZMod p) (W α)) i) :=
    subsingleton_of_tensor_field (K := k) hsub2
  have : Module.Flat ℤ (W α) := hflat
  have hsub4 := @Function.Injective.subsingleton _ _ _
    (gl2CohomologyBaseChangeMap_zmod_injective (V := W α) (p := p) (i := i)) hsub3
  convert hsub4
  exact Subsingleton.elim _ _

end GoodFiltrationAcyclicity

section TiltingTwo

/-- The tilting module `T(2) := Ad_{𝔽₂} = std ⊗ std∨` over `𝔽₂` with trivial central character
(`BS2` L673). -/
noncomputable abbrev tiltingTwo : GL2Mod (ZMod 2) :=
  adObj (ZMod 2)

/-- Over `𝔽₂`, the tilting module `T(2) = std ⊗ std∨` sits in the trace/traceless short exact
sequence `0 → ∇₀(0) → T(2) → ∇₀(2) → 0` (`BS2` L674). -/
theorem exists_shortExact_tiltingTwo :
    ∃ S : ShortComplex (GL2Mod (ZMod 2)),
      S.ShortExact ∧
        Nonempty (S.X₁ ≅ nablaSL (ZMod 2) 0) ∧
        Nonempty (S.X₂ ≅ tiltingTwo) ∧
        Nonempty (S.X₃ ≅ nablaSL (ZMod 2) 1) :=
  exists_shortExact_ad (ZMod 2)


/-- **`Ext¹_{GL₂, 𝔽₂}(T(2), V) = 0`** for every `V` whose geometric base change has a good
filtration (`BS2` L677). -/
theorem ext_one_tiltingTwo_subsingleton (V : GL2Mod (ZMod 2))
    (hV : ∀ (k : Type) [Field k] [Algebra (ZMod 2) k] [IsAlgClosed k],
      HasGoodFiltration k (gl2BaseChange k V)) :
    Subsingleton (gl2Ext (ZMod 2) tiltingTwo V 1) := by
  let _ : TauCeti.Comodule (ZMod 2) (OGL2 (ZMod 2)) (Module.Dual (ZMod 2) tiltingTwo) := TauCeti.Comodule.dual _ _ _
  obtain ⟨eExt⟩ := gl2Ext_equiv_cohomology_tensor_dual (ZMod 2) tiltingTwo V 1
  obtain ⟨eAd⟩ := adObj_dual_iso_self (ZMod 2)
  let k := AlgebraicClosure (ZMod 2)
  obtain ⟨eBC⟩ := gl2Cohomology_flatBaseChange (R := ZMod 2) k (tensorGL2 (ZMod 2) V tiltingTwo) 1
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_ad k
  obtain ⟨_, _, _, ⟨eAdBC⟩⟩ := gl2BaseChange_basic_isos (R := ZMod 2) k
  have hgood := hasGoodFiltration_of_iso ((gl2BaseChangeTensorIso V tiltingTwo).trans (tensorMapIso k (Iso.refl _) eAdBC))
    (hasGoodFiltration_tensor k (hV k) (.ext hS (.nabla 0 0 le_rfl e₁) (.nabla (-1) 1 (by omega) e₃) e₂.symm))
  have hsub1 := isZero_subsingleton (gl2Cohomology_isZero_of_hasGoodFiltration k hgood Nat.one_pos)
  have hsub2 : Subsingleton (k ⊗[ZMod 2] gl2Cohomology (ZMod 2) (tensorGL2 (ZMod 2) V tiltingTwo) 1) :=
    @Function.Injective.subsingleton _ _ _ eBC.toEquiv.injective hsub1
  have hsub3 : Subsingleton (gl2Cohomology (ZMod 2) (tensorGL2 (ZMod 2) V tiltingTwo) 1) :=
    subsingleton_of_tensor_field (K := k) hsub2
  exact @Function.Injective.subsingleton _ _ _
    (eExt.trans (((gl2CohomologyFunctor (ZMod 2) 1).mapIso (tensorMapIso (ZMod 2) (Iso.refl V) eAd)).toLinearEquiv.toAddEquiv)).toEquiv.injective
    hsub3

/-- Identification of `B`-cohomology of `V(j)` over `𝔽_p` with `Ext` from `∇₀(2j - 2)`
(`BS2` L665): `H^{i+1}(B_{𝔽_p}, V(j)) ≃+ Extⁱ_{GL₂, 𝔽_p}(∇₀(2j - 2), V)` for `j ≥ 1`, `i ≥ 0`. -/
theorem borelCohomology_twist_equiv_ext_nablaSL (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : 1 ≤ j)
    (i : ℕ) (V : GL2Mod (ZMod p)) :
    Nonempty (borelCohomology (ZMod p) (twistBModule (ZMod p) V (j : ℤ)) (i + 1) ≃+
      gl2Ext (ZMod p) (nablaSL (ZMod p) (j - 1)) V i) := by
  obtain ⟨eLeray, _⟩ := exists_borelCohomology_twist_iso_gl2Cohomology_weyl (ZMod p) j hj i
  have : Module.Finite (ZMod p) (nablaSL (ZMod p) (j - 1)) := (nablaSL_finite_flat (ZMod p) (j - 1)).1
  have : Module.Projective (ZMod p) (nablaSL (ZMod p) (j - 1)) := nablaSL_projective (ZMod p) (j - 1)
  let _ : TauCeti.Comodule (ZMod p) (OGL2 (ZMod p)) (Module.Dual (ZMod p) (nablaSL (ZMod p) (j - 1))) :=
    TauCeti.Comodule.dual _ _ _
  obtain ⟨eDual⟩ := nablaSL_dual_iso_weylSL (ZMod p) (j - 1)
  obtain ⟨eExt⟩ := gl2Ext_equiv_cohomology_tensor_dual (ZMod p) (nablaSL (ZMod p) (j - 1)) V i
  exact ⟨((eLeray V).toLinearEquiv.toAddEquiv.trans
    (((gl2CohomologyFunctor (ZMod p) i).mapIso (tensorMapIso (ZMod p) (Iso.refl V) eDual.symm)).toLinearEquiv.toAddEquiv)).trans eExt.symm⟩

end TiltingTwo

end RationalGL2
