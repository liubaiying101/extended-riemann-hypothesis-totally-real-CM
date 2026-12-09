module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenCurve
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenModel
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Normal Projective Curve `X₁(M')_O` and Identification of the Finite Chart with `Y₁(M')_O`

Defines `xOneGen O hM'4 hM' := projectiveLineNormalization O (xOneGenCoord O hM'4 hM')`,
proves finiteness and integral closure properties on both charts, identifies
`projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM') ≃ₐ[O] yOneBaseRing O M'`,
and deduces `isNormalScheme_xOneGen` and `smooth_finiteChartGen`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial
  TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section CurveGen

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]

private lemma finite_and_frac_integralClosure_gen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    (A : Subalgebra O (xOneField O M')) (e : A ≃ₐ[O] Polynomial O)
    (huA : ((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ) : xOneField O M') ∈ A ∨
      (((xOneGenCoord O hM'4 hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M') ∈ A) :
    Module.Finite A (integralClosure A (xOneField O M')) ∧
      IsIntegrallyClosed (integralClosure A (xOneField O M')) ∧
      IsFractionRing (integralClosure A (xOneField O M')) (xOneField O M') := by
  let K := FractionRing A
  let L := xOneField O M'
  let hg : Function.Injective (algebraMap A L) := fun _ _ h ↦ Subtype.ext h
  let fK : K →+* L := IsFractionRing.lift hg
  let _ : Algebra K L := fK.toAlgebra
  have hsc : IsScalarTower A K L :=
    .of_algebraMap_eq fun a ↦ (IsFractionRing.lift_algebraMap hg a).symm
  have huK : ((xOneGenCoord O hM'4 hM' : Lˣ) : L) ∈ (algebraMap K L).range := by
    rcases huA with h | h
    · exact ⟨algebraMap A K ⟨_, h⟩, IsFractionRing.lift_algebraMap hg _⟩
    · refine ⟨(algebraMap A K ⟨_, h⟩)⁻¹, ?_⟩
      rw [map_inv₀, (IsScalarTower.algebraMap_apply A K L _).symm]
      change ((((xOneGenCoord O hM'4 hM')⁻¹ : Lˣ) : L))⁻¹ = _
      rw [Units.val_inv_eq_inv_val, inv_inv]
  obtain ⟨uK, huK_eq⟩ := huK
  let φ_polyK : Polynomial O →+* K :=
    Polynomial.eval₂RingHom ((algebraMap A K).comp (algebraMap O A)) uK
  have hφK_L (p : Polynomial O) :
      algebraMap K L (φ_polyK p) =
        algebraMap (yOneBaseRing O M') L
          (Polynomial.eval₂RingHom (baseToYOneRingHom O M') (jUniv O M' - 1728) p) := by
    have hp1 : algebraMap K L (φ_polyK p) = polyToXOneFieldGen O hM'4 hM' p := by
      change fK (Polynomial.eval₂ ((algebraMap A K).comp (algebraMap O A)) uK p) = _
      rw [Polynomial.hom_eval₂, polyToXOneFieldGen, Polynomial.aeval_def]
      congr 1
      ext r
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap hg]
      rfl
    have hp2 : polyToXOneFieldGen O hM'4 hM' p =
        algebraMap (yOneBaseRing O M') L
          (Polynomial.eval₂RingHom (baseToYOneRingHom O M') (jUniv O M' - 1728) p) := by
      change Polynomial.aeval _ p = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, xOneGenCoord_val]
      rfl
    exact hp1.trans hp2
  let φ_base : Polynomial O →+* yOneBaseRing O M' :=
    Polynomial.eval₂RingHom (baseToYOneRingHom O M') (jUniv O M' - 1728)
  have hfin_base : φ_base.Finite := ringHomFinite_yOneBase_over_jSub O hM'4 hM'
  let _ := φ_base.toAlgebra
  obtain ⟨n, s, hs⟩ := @Module.Finite.exists_fin (Polynomial O) (yOneBaseRing O M') _ _ _ hfin_base
  let V : Submodule K L :=
    Submodule.span K (Set.range fun i ↦ algebraMap (yOneBaseRing O M') L (s i))
  have hbase_mem (b : yOneBaseRing O M') : algebraMap (yOneBaseRing O M') L b ∈ V := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial O)).mp
      (hs ▸ Submodule.mem_top : b ∈ Submodule.span (Polynomial O) (Set.range s))
    rw [← hc, map_sum]
    refine sum_mem fun i _ ↦ ?_
    change algebraMap (yOneBaseRing O M') L (φ_base (c i) * s i) ∈ V
    rw [map_mul, ← hφK_L, ← Algebra.smul_def]
    exact V.smul_mem (φ_polyK (c i)) (Submodule.subset_span ⟨i, rfl⟩)
  let E : Subalgebra K L :=
    { carrier := V
      one_mem' := map_one (algebraMap (yOneBaseRing O M') L) ▸ hbase_mem 1
      zero_mem' := V.zero_mem
      add_mem' := fun ha hb ↦ V.add_mem ha hb
      mul_mem' := fun {x y} hx hy ↦ by
        refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ V) (mem := fun z hz ↦ ?_)
          (zero := by rw [zero_mul]; exact V.zero_mem)
          (add := fun a b _ _ ha hb ↦ by rw [add_mul]; exact V.add_mem ha hb)
          (smul := fun r a _ ha ↦ by rw [Algebra.smul_mul_assoc]; exact V.smul_mem r ha) hx
        obtain ⟨i, rfl⟩ := hz
        refine Submodule.span_induction (p := fun b _ ↦ _ * b ∈ V) (mem := fun w hw ↦ ?_)
          (zero := by rw [mul_zero]; exact V.zero_mem)
          (add := fun a b _ _ ha hb ↦ by rw [mul_add]; exact V.add_mem ha hb)
          (smul := fun r a _ ha ↦ by rw [Algebra.mul_smul_comm]; exact V.smul_mem r ha) hy
        obtain ⟨j, rfl⟩ := hw; rw [← map_mul]; exact hbase_mem (s i * s j)
      algebraMap_mem' := fun k ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact V.smul_mem k (map_one (algebraMap (yOneBaseRing O M') L) ▸ hbase_mem 1) }
  let gE : (Fin n → K) →ₗ[K] E :=
    { toFun := fun c ↦ ⟨∑ i, c i • algebraMap (yOneBaseRing O M') L (s i),
        sum_mem fun i _ ↦ V.smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul] }
  have : FiniteDimensional K E := Module.Finite.of_surjective gE fun ⟨x, hx⟩ ↦
    let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hx : x ∈ V)
    ⟨c, Subtype.ext hc⟩
  have hEinv (x : E) (hx : x ≠ 0) : ∃ y : E, x * y = 1 :=
    (LinearMap.injective_iff_surjective.mp (show Function.Injective (LinearMap.mulLeft K x)
      from fun _ _ h ↦ mul_left_cancel₀ hx h)) 1
  have hE_top : E = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := yOneBaseRing O M') z
    have hbE : algebraMap (yOneBaseRing O M') L b ≠ 0 := by
      simpa using (IsFractionRing.injective (yOneBaseRing O M') L).ne
        (mem_nonZeroDivisors_iff_ne_zero.mp hb0)
    obtain ⟨w, hw⟩ := hEinv ⟨algebraMap (yOneBaseRing O M') L b, hbase_mem b⟩
      (Subtype.coe_ne_coe.mp hbE)
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right (congrArg Subtype.val hw)]
    exact E.mul_mem (hbase_mem a) w.property
  have hfinKL : FiniteDimensional K L := Module.Finite.equiv (LinearEquiv.ofBijective
    E.val.toLinearMap ⟨Subtype.coe_injective, fun z ↦ ⟨⟨z, hE_top.ge trivial⟩, rfl⟩⟩)
  have := isNoetherianRing_of_ringEquiv (Polynomial O) e.symm.toRingEquiv
  have := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have hinjOL : Function.Injective (algebraMap O L) :=
    (IsFractionRing.injective (yOneBaseRing O M') L).comp (baseToYOneRingHom_injective O hM'4 hM')
  have : CharZero A := ⟨fun a b h ↦ Nat.cast_injective (hinjOL (by simpa using congrArg A.val h))⟩
  have : CharZero K := IsFractionRing.charZero A
  have : Algebra.IsSeparable K L := inferInstance
  have hfrac : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  have hcl : IsIntegralClosure (integralClosure A L) A L := integralClosure.isIntegralClosure A L
  have hnorm : IsIntegrallyClosed (integralClosure A L) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := ↥(integralClosure A L)) L).mpr
      (@IsIntegrallyClosedIn.of_isIntegralClosure A (integralClosure A L) _ _ _ L _ _ _ _ hcl)
  exact ⟨IsIntegralClosure.finite A K L (integralClosure A L), hnorm, hfrac⟩

/-- Normal projective modular curve `X₁(M')_O` for arbitrary odd `M' ≥ 5`. -/
abbrev xOneGen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) : Scheme.{0} :=
  projectiveLineNormalization O (xOneGenCoord O hM'4 hM')

lemma finite_xOneGenFiniteChart (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Module.Finite (Algebra.adjoin O {((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ) : xOneField O M')})
      (projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM')) :=
  (finite_and_frac_integralClosure_gen O hM'4 hM' _ (adjoinCoordGenEquivPoly O hM'4 hM')
    (Or.inl (Algebra.subset_adjoin rfl))).1

lemma isIntegrallyClosed_xOneGenFiniteChart (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsIntegrallyClosed (projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM')) :=
  (finite_and_frac_integralClosure_gen O hM'4 hM' _ (adjoinCoordGenEquivPoly O hM'4 hM')
    (Or.inl (Algebra.subset_adjoin rfl))).2.1

lemma isFractionRing_xOneGenFiniteChart (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsFractionRing (projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM'))
      (xOneField O M') :=
  (finite_and_frac_integralClosure_gen O hM'4 hM' _ (adjoinCoordGenEquivPoly O hM'4 hM')
    (Or.inl (Algebra.subset_adjoin rfl))).2.2

lemma finite_xOneGenInfinityChart (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Module.Finite (Algebra.adjoin O {(((xOneGenCoord O hM'4 hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M')})
      (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) :=
  (finite_and_frac_integralClosure_gen O hM'4 hM' _ (adjoinCoordInvGenEquivPoly O hM'4 hM')
    (Or.inr (Algebra.subset_adjoin rfl))).1

lemma isIntegrallyClosed_xOneGenInfinityChart (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsIntegrallyClosed (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) :=
  (finite_and_frac_integralClosure_gen O hM'4 hM' _ (adjoinCoordInvGenEquivPoly O hM'4 hM')
    (Or.inr (Algebra.subset_adjoin rfl))).2.1

lemma isFractionRing_xOneGenInfinityChart (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsFractionRing (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
      (xOneField O M') :=
  (finite_and_frac_integralClosure_gen O hM'4 hM' _ (adjoinCoordInvGenEquivPoly O hM'4 hM')
    (Or.inr (Algebra.subset_adjoin rfl))).2.2

/-- `xOneGen O hM'4 hM'` is a normal scheme. -/
theorem isNormalScheme_xOneGen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsNormalScheme (xOneGen O hM'4 hM') := by
  let u := xOneGenCoord O hM'4 hM'
  have h0 : IsNormalScheme (Spec (.of (projectiveLineNormalization.finiteChart O u))) := by
    have := isIntegrallyClosed_xOneGenFiniteChart O hM'4 hM'
    exact (isNormalScheme_Spec_iff _).mpr inferInstance
  have h1 : IsNormalScheme (Spec (.of (projectiveLineNormalization.infinityChart O u))) := by
    have := isIntegrallyClosed_xOneGenInfinityChart O hM'4 hM'
    exact (isNormalScheme_Spec_iff _).mpr inferInstance
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun x ↦ ?_
  have hx : x ∈ Set.range (projectiveLineNormalization.ιFinite O u) ∪
      Set.range (projectiveLineNormalization.ιInfinity O u) :=
    (projectiveLineNormalization.range_ιFinite_union_range_ιInfinity O u).ge trivial
  rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨_, projectiveLineNormalization.ιFinite O u, inferInstance, h0, y, rfl⟩
  · exact ⟨_, projectiveLineNormalization.ιInfinity O u, inferInstance, h1, y, rfl⟩

/-- `projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM')` is `O`-isomorphic
to `yOneBaseRing O M'`. -/
def finiteChartGenEquivYOneBase (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM') ≃ₐ[O]
      yOneBaseRing O M' := by
  let u := xOneGenCoord O hM'4 hM'
  let A₀ := Algebra.adjoin O {(u : xOneField O M')}
  let φ_base : Polynomial O →+* yOneBaseRing O M' :=
    Polynomial.eval₂RingHom (baseToYOneRingHom O M') (jUniv O M' - 1728)
  have hfin_base : φ_base.Finite := ringHomFinite_yOneBase_over_jSub O hM'4 hM'
  let φA₀ : A₀ →ₐ[O] yOneBaseRing O M' :=
    { toRingHom := φ_base.comp (adjoinCoordGenEquivPoly O hM'4 hM').toRingHom
      commutes' := fun r ↦ by
        change φ_base ((adjoinCoordGenEquivPoly O hM'4 hM') (algebraMap O A₀ r)) =
          algebraMap O (yOneBaseRing O M') r
        rw [AlgEquiv.commutes]
        change φ_base (Polynomial.C r) = baseToYOneRingHom O M' r
        simp [φ_base] }
  have hφA₀_L : ∀ a : A₀,
      algebraMap (yOneBaseRing O M') (xOneField O M') (φA₀ a) = (a : xOneField O M') := by
    let ψ₁ : A₀ →ₐ[O] xOneField O M' :=
      (IsScalarTower.toAlgHom O (yOneBaseRing O M') (xOneField O M')).comp φA₀
    let ψ₂ : A₀ →ₐ[O] xOneField O M' := A₀.val
    suffices h : ψ₁ = ψ₂ from fun a ↦ AlgHom.congr_fun h a
    have hcomp : ψ₁.comp (adjoinCoordGenEquivPoly O hM'4 hM').symm.toAlgHom =
        ψ₂.comp (adjoinCoordGenEquivPoly O hM'4 hM').symm.toAlgHom := by
      apply Polynomial.algHom_ext
      change algebraMap (yOneBaseRing O M') (xOneField O M')
        (φ_base ((adjoinCoordGenEquivPoly O hM'4 hM') ((adjoinCoordGenEquivPoly O hM'4 hM').symm Polynomial.X))) =
        ((adjoinCoordGenEquivPoly O hM'4 hM').symm Polynomial.X : xOneField O M')
      rw [AlgEquiv.apply_symm_apply]
      have hu_map : (adjoinCoordGenEquivPoly O hM'4 hM')
            ⟨(u : xOneField O M'), Algebra.subset_adjoin rfl⟩ = Polynomial.X := by
        change (AlgEquiv.ofInjective (polyToXOneFieldGen O hM'4 hM')
          (polyToXOneFieldGen_injective O hM'4 hM')).symm
          ⟨(u : xOneField O M'), ⟨Polynomial.X, by simp [polyToXOneFieldGen, u]⟩⟩ = Polynomial.X
        have hpt : (⟨(u : xOneField O M'), ⟨Polynomial.X, by simp [polyToXOneFieldGen, u]⟩⟩ :
              (polyToXOneFieldGen O hM'4 hM').range) =
            (AlgEquiv.ofInjective (polyToXOneFieldGen O hM'4 hM')
              (polyToXOneFieldGen_injective O hM'4 hM')) Polynomial.X := by
          ext1
          have h1 := AlgEquiv.ofInjective_apply (polyToXOneFieldGen O hM'4 hM')
            (polyToXOneFieldGen_injective O hM'4 hM') Polynomial.X
          exact (by simp [polyToXOneFieldGen, u] :
            (u : xOneField O M') = polyToXOneFieldGen O hM'4 hM' Polynomial.X).trans h1.symm
        rw [hpt, AlgEquiv.symm_apply_apply]
      have hX_right : ((adjoinCoordGenEquivPoly O hM'4 hM').symm Polynomial.X : xOneField O M') =
          (u : xOneField O M') :=
        congrArg Subtype.val ((adjoinCoordGenEquivPoly O hM'4 hM').symm_apply_eq.mpr hu_map.symm)
      rw [hX_right]
      simp [φ_base, u, xOneGenCoord_val]
    ext a
    have h1 := AlgHom.congr_fun hcomp ((adjoinCoordGenEquivPoly O hM'4 hM') a)
    simpa using h1
  let _ : Algebra A₀ (yOneBaseRing O M') := φA₀.toRingHom.toAlgebra
  have hfinA₀ : Module.Finite A₀ (yOneBaseRing O M') :=
    RingHom.Finite.comp hfin_base
      (RingHom.Finite.of_surjective _ (adjoinCoordGenEquivPoly O hM'4 hM').surjective)
  have _ : IsScalarTower A₀ (yOneBaseRing O M') (xOneField O M') :=
    .of_algebraMap_eq fun a ↦ (hφA₀_L a).symm
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base :=
    EllObj.isAffine_yOne_base _ M' (spec_residueField_ne_zero_of_isUnit hM')
  have hy_norm : IsIntegrallyClosed (yOneBaseRing O M') :=
    (isNormalScheme_yOne O hM'4 hM').isIntegrallyClosed_of_isAffineOpen (isAffineOpen_top _)
  let f : yOneBaseRing O M' →ₐ[O] projectiveLineNormalization.finiteChart O u :=
    { toFun := fun b ↦ ⟨algebraMap (yOneBaseRing O M') (xOneField O M') b,
        (IsIntegral.of_finite A₀ b).map (IsScalarTower.toAlgHom A₀ (yOneBaseRing O M') (xOneField O M'))⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext rfl }
  refine (AlgEquiv.ofBijective f ⟨fun a b h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩).symm
  · exact IsFractionRing.injective (yOneBaseRing O M') (xOneField O M') (congrArg Subtype.val h)
  · have hz_y : IsIntegral (yOneBaseRing O M') z := hz.tower_top
    obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff
      (R := yOneBaseRing O M') (K := xOneField O M')).mp hz_y
    exact ⟨b, Subtype.ext hb⟩

end CurveGen

end Lib.HilbertModularForms.Geometry.Classical.X1
