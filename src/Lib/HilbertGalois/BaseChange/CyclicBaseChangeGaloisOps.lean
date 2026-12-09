module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.QuatHeckeGaloisOps
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Galois intertwiner invariance and Hecke conjugation on `baseChangeQuat D L`

Operator-level properties of `galoisIntertwiner D σ k` (`(I_σ f)(g) = s_σ(f(galoisAdelic σ⁻¹ g))`):
* `galoisIntertwiner_mem_definiteQuatFormsChar`: `I_σ` preserves `DefiniteQuatFormsChar`;
* `galoisIntertwiner_quatHeckeOp`, `galoisAdelic_diagAtPlace`: conjugation of `quatHeckeOp` and
  `diagAtPlace` by `galoisAdelic D σ`;
* `galoisIntertwiner_quatHeckeT`, `galoisIntertwiner_quatHeckeU`: `I_σ` shifts `T_w` to
  `T_{w.comap σ⁻¹}` at maximal-compact places and commutes with `U_w` at `σ`-fixed `K₁`-places.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section GaloisOps

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private lemma continuous_galoisAdelic (D : QuatAlg F) (σ : L ≃ₐ[F] L) :
    Continuous (galoisAdelic D σ) := by
  let f : (baseChangeQuat D L).AdelicRing → (baseChangeQuat D L).AdelicRing := fun x ↦
    ⟨New.adeleMap (σ : L →+* L) x.re, New.adeleMap (σ : L →+* L) x.imI,
      New.adeleMap (σ : L →+* L) x.imJ, New.adeleMap (σ : L →+* L) x.imK⟩
  have hc : Continuous (QuaternionAlgebra.equivTuple (algebraMap L (New.𝔸f L) (baseChangeQuat D L).a)
      0 (algebraMap L (New.𝔸f L) (baseChangeQuat D L).b)) := continuous_induced_dom
  have hring : Continuous f := by
    rw [continuous_induced_rng]; refine continuous_pi fun i ↦ ?_; fin_cases i
    · exact (New.continuous_adeleMap _).comp ((continuous_apply 0).comp hc)
    · exact (New.continuous_adeleMap _).comp ((continuous_apply 1).comp hc)
    · exact (New.continuous_adeleMap _).comp ((continuous_apply 2).comp hc)
    · exact (New.continuous_adeleMap _).comp ((continuous_apply 3).comp hc)
  refine Units.continuous_iff.mpr ⟨hring.comp Units.continuous_val, ?_⟩
  have hinv : (fun g : (baseChangeQuat D L).QuatAdelic ↦
      ((galoisAdelic D σ g)⁻¹ : (baseChangeQuat D L).QuatAdelic).val) =
      fun g ↦ f (g⁻¹ : (baseChangeQuat D L).QuatAdelic).val := by
    ext g <;> simp [f, ← map_inv] <;> rfl
  exact hinv ▸ hring.comp (Units.continuous_iff.mp continuous_id).2

private lemma adeleNorm_adeleMap (σ : L ≃ₐ[F] L) (x : New.𝔸f L) :
    New.adeleNorm F L (New.adeleMap (σ : L →+* L) x) = New.adeleNorm F L x := by
  refine New.denseRange_algebraMap_finAdele.eq (fun y ↦ ?_)
    ((New.continuous_adeleNorm F L).comp (New.continuous_adeleMap _))
    (New.continuous_adeleNorm F L) x
  dsimp only [Function.comp_apply]
  rw [New.adeleMap_algebraMap, New.adeleNorm_algebraMap, New.adeleNorm_algebraMap]
  exact congrArg _ (Algebra.norm_eq_of_algEquiv σ y)

omit [NumberField F] [NumberField L] in
private lemma infPlaceComap_embedding [NumberField.IsTotallyReal L] (σ : L ≃ₐ[F] L)
    (τ : InfinitePlace L) : (infPlaceComap σ τ).embedding = τ.embedding.comp σ.toRingHom :=
  InfinitePlace.embedding_mk_eq_of_isReal (NumberField.IsTotallyReal.complexEmbedding_isReal _)

private lemma quatComplexSplit_congr {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {ha₁ : a₁ ≠ 0} {hb₁ : b₁ ≠ 0} {ha₂ : a₂ ≠ 0} {hb₂ : b₂ ≠ 0} {x₁ : ℍ[ℂ, a₁, b₁]} {x₂ : ℍ[ℂ, a₂, b₂]}
    (hre : x₁.re = x₂.re) (hi : x₁.imI = x₂.imI) (hj : x₁.imJ = x₂.imJ) (hk : x₁.imK = x₂.imK) :
    (quatComplexSplit a₁ b₁ ha₁ hb₁).toMulEquiv x₁ =
      (quatComplexSplit a₂ b₂ ha₂ hb₂).toMulEquiv x₂ := by
  subst ha hb; congr 1; exact QuaternionAlgebra.ext hre hi hj hk

omit [NumberField F] in
private lemma toGL2Complex_galoisCarrier [NumberField.IsTotallyReal L] (D : QuatAlg F)
    (σ : L ≃ₐ[F] L) (τ : InfinitePlace L) (x : (baseChangeQuat D L).Carrierˣ) :
    (baseChangeQuat D L).toGL2Complex τ (galoisCarrier D σ x) =
      (baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ) x := by
  apply Units.ext
  simp only [QuatAlg.toGL2Complex, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map,
    MulEquiv.coe_toMonoidHom]
  have hcomp (c : F) :
      τ.embedding (algebraMap F L c) = (infPlaceComap σ τ).embedding (algebraMap F L c) := by
    rw [infPlaceComap_embedding, RingHom.comp_apply]; exact (congrArg τ.embedding (σ.commutes c)).symm
  refine quatComplexSplit_congr (hcomp D.a) (hcomp D.b) ?_ ?_ ?_ ?_ <;>
    simp [infPlaceComap_embedding, quatMap, galoisCarrier]

omit [NumberField F] in
private lemma galoisWeightMap_weightRep [NumberField.IsTotallyReal L] (D : QuatAlg F)
    (σ : L ≃ₐ[F] L) (k : ℕ) (γ : (baseChangeQuat D L).Carrierˣ)
    (v : QuatWeightSpace L (QuatWeight.parallel k)) :
    galoisWeightMap σ k ((baseChangeQuat D L).weightRep (QuatWeight.parallel k)
        (galoisCarrier D σ.symm γ) v) =
      (baseChangeQuat D L).weightRep (QuatWeight.parallel k) γ (galoisWeightMap σ k v) := by
  classical
  let e : InfinitePlace L ≃ InfinitePlace L :=
    { toFun := infPlaceComap σ.symm, invFun := infPlaceComap σ
      left_inv := fun _ ↦ InfinitePlace.embedding_injective L (by ext x; simp [infPlaceComap_embedding])
      right_inv := fun _ ↦ InfinitePlace.embedding_injective L (by ext x; simp [infPlaceComap_embedding]) }
  let ePi : (InfinitePlace L → Fin (k - 2 + 1)) ≃ (InfinitePlace L → Fin (k - 2 + 1)) :=
    { toFun := fun j τ ↦ j (e τ), invFun := fun j τ ↦ j (e.symm τ)
      left_inv := fun j ↦ funext fun τ ↦ congrArg j (e.apply_symm_apply τ)
      right_inv := fun j ↦ funext fun τ ↦ congrArg j (e.symm_apply_apply τ) }
  ext idx; dsimp only [galoisWeightMap, LinearEquiv.coe_mk, QuatAlg.weightRep, QuatAlg.weightRepOn]
  erw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec, dotProduct, QuatWeight.parallel, zpow_zero, Finset.prod_const_one, one_mul, id_eq]
  symm; refine Fintype.sum_equiv ePi _ _ fun j ↦ ?_; dsimp only [ePi, Equiv.coe_fn_mk]
  congr 1; refine (Fintype.prod_equiv e _ _ fun τ ↦ ?_).symm; rw [toGL2Complex_galoisCarrier]; rfl

omit [NumberField F] in
private lemma galoisIntertwiner_right_inv [NumberField.IsTotallyReal L] (D : QuatAlg F)
    (σ : L ≃ₐ[F] L) (k : ℕ) (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_symm : ∀ g ∈ K_L, galoisAdelic D σ.symm g ∈ K_L)
    {f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)}
    (hf : ∀ u ∈ K_L, ∀ x, f (x * u) = f x) :
    ∀ u ∈ K_L, ∀ x, galoisIntertwiner D σ k f (x * u) = galoisIntertwiner D σ k f x := fun u hu x ↦ by
  change galoisWeightMap σ k (f (galoisAdelic D σ.symm (x * u))) = galoisWeightMap σ k (f (galoisAdelic D σ.symm x))
  rw [map_mul, hf _ (hK_symm u hu)]

omit [NumberField F] [NumberField L] in
private lemma comap_symm_comap (σ : L ≃ₐ[F] L) (w : New.FinPlace L) :
    New.FinPlace.comap σ.toRingHom (New.FinPlace.comap σ.symm.toRingHom w) = w := by
  ext x; rw [New.FinPlace.mem_comap, New.FinPlace.mem_comap]
  rw [show RingOfIntegers.mapRingHom σ.symm.toRingHom (RingOfIntegers.mapRingHom σ.toRingHom x) = x
    from Subtype.ext (σ.symm_apply_apply x.1)]

private lemma baseChangeFinSplit_map_locMap (D : QuatAlg F) (σ : L ≃ₐ[F] L)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {w w' : New.FinPlace L} (hw' : New.FinPlace.comap σ.toRingHom w' = w)
    (x : (baseChangeQuat D L).atFinPlace w) :
    (baseChangeFinSplit D rfl (φ (w.below F)) x).map (New.locMap σ.toRingHom hw') =
      baseChangeFinSplit D rfl (φ (w'.below F)) ⟨New.locMap σ.toRingHom hw' x.re,
        New.locMap σ.toRingHom hw' x.imI, New.locMap σ.toRingHom hw' x.imJ,
        New.locMap σ.toRingHom hw' x.imK⟩ := by
  let f_loc := New.locMap σ.toRingHom hw'
  have hbelow : w'.below F = w.below F := by
    ext a; rw [New.FinPlace.mem_comap, New.FinPlace.mem_comap, ← hw', New.FinPlace.mem_comap]
    rw [show RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) a) =
      RingOfIntegers.mapRingHom (algebraMap F L) a from Subtype.ext (σ.commutes a.1)]
  have h_aux (u' : New.FinPlace F) (hu' : w'.below F = u') (heq : u' = w.below F) :
      (baseChangeFinSplit D rfl (φ (w.below F)) x).map f_loc =
        baseChangeFinSplit D hu' (φ u') ⟨f_loc x.re, f_loc x.imI, f_loc x.imJ, f_loc x.imK⟩ := by
    subst heq
    have hcomp : f_loc.comp (New.locMap (algebraMap F L) (rfl : w.below F = w.below F)) =
        New.locMap (algebraMap F L) hu' := by
      refine RingHom.ext ((IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F (w.below F)).eq
        (fun a ↦ ?_) ((New.continuous_locMap _ hw').comp (New.continuous_locMap _ rfl)) (New.continuous_locMap _ hu'))
      change f_loc (New.locMap (algebraMap F L) rfl (algebraMap F (New.LocField (w.below F)) a)) = _
      rw [New.locMap_algebraMap, New.locMap_algebraMap, New.locMap_algebraMap]
      change algebraMap L (New.LocField w') (σ (algebraMap F L a)) = _; rw [σ.commutes]
    refine Matrix.ext fun i j ↦ ?_; rw [Matrix.map_apply]
    change f_loc ((x.re • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) +
      x.imI • ((φ (w.below F) quatUnitI).map (New.locMap (algebraMap F L) rfl)) +
      x.imJ • ((φ (w.below F) quatUnitJ).map (New.locMap (algebraMap F L) rfl)) +
      x.imK • ((φ (w.below F) quatUnitK).map (New.locMap (algebraMap F L) rfl))) i j) =
      ((f_loc x.re • 1 + f_loc x.imI • ((φ (w.below F) quatUnitI).map (New.locMap (algebraMap F L) hu')) +
      f_loc x.imJ • ((φ (w.below F) quatUnitJ).map (New.locMap (algebraMap F L) hu')) +
      f_loc x.imK • ((φ (w.below F) quatUnitK).map (New.locMap (algebraMap F L) hu'))) i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
      Matrix.one_apply, apply_ite f_loc, map_one, map_zero, Matrix.map_apply]
    simp only [← RingHom.comp_apply, hcomp]
  exact h_aux (w'.below F) rfl hbelow

omit [NumberField F] in
private lemma diagGL_map_locInt (w : New.FinPlace L) (u₀ : (New.LocInt w)ˣ) :
    (TauCeti.diagGL ![u₀, 1] : GL (Fin 2) (New.LocInt w)).map (algebraMap (New.LocInt w) (New.LocField w)) =
      TauCeti.diagGL ![Units.map (New.LocInt w).subtype.toMonoidHom u₀, 1] := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_); rw [Matrix.GeneralLinearGroup.map, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply,
    Matrix.map_apply, TauCeti.diagGL_coe, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp

omit [NumberField F] in
private lemma symm_mem_of_iff (D : QuatAlg F) (σ : L ≃ₐ[F] L)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic) (hK_iff : ∀ u, u ∈ K_L ↔ galoisAdelic D σ u ∈ K_L) :
    ∀ u ∈ K_L, galoisAdelic D σ.symm u ∈ K_L := fun u hu ↦
  (hK_iff _).mpr (by change galoisAdelic D σ ((galoisAdelic D σ).symm u) ∈ K_L; rw [(galoisAdelic D σ).apply_symm_apply]; exact hu)

/-- `galoisIntertwiner D σ k` preserves `DefiniteQuatFormsChar` for any `galoisAdelic D σ.symm`-
stable level `K_L` and norm-pulled-back central character `ω ∘ adeleNorm`. -/
theorem galoisIntertwiner_mem_definiteQuatFormsChar
    [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ) (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_symm : ∀ g ∈ K_L, galoisAdelic D σ.symm g ∈ K_L) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    {f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatFormsChar (baseChangeQuat D L) k K_L
      (ω.comp (Units.map (New.adeleNorm F L)))) :
    galoisIntertwiner D σ k f ∈ DefiniteQuatFormsChar (baseChangeQuat D L) k K_L
      (ω.comp (Units.map (New.adeleNorm F L))) := by
  refine ⟨⟨(hf.1.1.comp_continuous (continuous_galoisAdelic D σ.symm)).comp (galoisWeightMap σ k),
    fun γ g ↦ ?_, galoisIntertwiner_right_inv D σ k K_L hK_symm hf.1.2.2⟩, fun z g ↦ ?_⟩
  · change galoisWeightMap σ k (f (galoisAdelic D σ.symm ((baseChangeQuat D L).diagEmb γ * g))) = _
    rw [map_mul, show galoisAdelic D σ.symm ((baseChangeQuat D L).diagEmb γ) =
        (baseChangeQuat D L).diagEmb (galoisCarrier D σ.symm γ) from
      Units.ext <| QuaternionAlgebra.ext (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _)
        (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _), hf.1.2.1, galoisWeightMap_weightRep]; rfl
  · change galoisWeightMap σ k (f (galoisAdelic D σ.symm (g * (baseChangeQuat D L).scalarAdelic z))) = _
    rw [map_mul, show galoisAdelic D σ.symm ((baseChangeQuat D L).scalarAdelic z) =
        (baseChangeQuat D L).scalarAdelic (Units.map (New.adeleMap (σ.symm : L →+* L)).toMonoidHom z)
      from Units.ext <| QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _), hf.2, map_smul]
    simp only [MonoidHom.comp_apply, show Units.map (New.adeleNorm F L)
        (Units.map (New.adeleMap (σ.symm : L →+* L)).toMonoidHom z) =
        Units.map (New.adeleNorm F L) z from Units.ext (adeleNorm_adeleMap σ.symm z.val)]; rfl

/-- `galoisIntertwiner D σ k` conjugates `quatHeckeOp g K_L` to
`quatHeckeOp (galoisAdelic D σ g) K_L` on right-`K_L`-invariant functions. -/
theorem galoisIntertwiner_quatHeckeOp
    [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ) (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_iff : ∀ u, u ∈ K_L ↔ galoisAdelic D σ u ∈ K_L) (g : (baseChangeQuat D L).QuatAdelic)
    (hfin : Finite (DoubleCoset.DecompQuotient K_L K_L g))
    {f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)}
    (hf : ∀ u ∈ K_L, ∀ x, f (x * u) = f x) :
    galoisIntertwiner D σ k (quatHeckeOp g K_L f) =
      quatHeckeOp (galoisAdelic D σ g) K_L (galoisIntertwiner D σ k f) := by
  classical
  let _ := ‹NumberField F›; let D_L := baseChangeQuat D L; let τ := galoisAdelic D σ
  have hK_symm := symm_mem_of_iff D σ K_L hK_iff
  let τ_K : K_L ≃* K_L :=
    { toFun := fun u ↦ ⟨τ u.1, (hK_iff u.1).mp u.2⟩, invFun := fun u ↦ ⟨τ.symm u.1, hK_symm u.1 u.2⟩
      left_inv := fun u ↦ Subtype.ext (τ.symm_apply_apply u.1)
      right_inv := fun u ↦ Subtype.ext (τ.apply_symm_apply u.1)
      map_mul' := fun u v ↦ Subtype.ext (map_mul τ u.1 v.1) }
  have hsub : ((ConjAct.toConjAct g • K_L).subgroupOf K_L).map τ_K.toMonoidHom =
      (ConjAct.toConjAct (τ g) • K_L).subgroupOf K_L := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    refine ⟨?_, fun hx_mem ↦ ⟨⟨τ.symm x, hK_symm x hx⟩, ?_, Subtype.ext (τ.apply_symm_apply x)⟩⟩
    · rintro ⟨⟨y, _⟩, hy_mem, hyx⟩; have hyx' : τ y = x := congrArg Subtype.val hyx
      rw [← hyx', show (τ g)⁻¹ * τ y * τ g = τ (g⁻¹ * y * g) by simp [map_mul, map_inv]]; exact (hK_iff _).mp hy_mem
    · rw [hK_iff, map_mul, map_mul, map_inv, τ.apply_symm_apply]; exact hx_mem
  let e := TauCeti.QuotientGroup.congrOfMapEq τ_K hsub
  have : Finite (DecompQuotient K_L K_L (τ g)) := Finite.of_equiv _ e
  let _ := Fintype.ofFinite (DecompQuotient K_L K_L g)
  let _ := Fintype.ofFinite (DecompQuotient K_L K_L (τ g))
  ext1 x; change galoisWeightMap σ k ((quatHeckeOp g K_L f) (τ.symm x)) = _
  simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply, map_sum]
  refine Fintype.sum_bijective e e.bijective _ _ fun v ↦ ?_
  have hev : e v = QuotientGroup.mk (τ_K v.out) :=
    (congrArg e (QuotientGroup.out_eq' v).symm).trans (TauCeti.QuotientGroup.congrOfMapEq_mk τ_K hsub v.out)
  have hconj := DoubleCoset.conj_mem_of_mk_eq (τ g) ((QuotientGroup.out_eq' (e v)).trans hev).symm
  have hmul : x * ((e v).out * τ g) =
      (x * (τ v.out * τ g)) * ((τ g)⁻¹ * ((τ_K v.out : D_L.QuatAdelic)⁻¹ * (e v).out) * τ g) := by
    change x * ((e v).out * τ g) = (x * (τ v.out * τ g)) * ((τ g)⁻¹ * ((τ v.out)⁻¹ * (e v).out) * τ g); group
  change galoisWeightMap σ k (f (τ.symm x * (v.out * g))) = (galoisIntertwiner D σ k f) (x * ((e v).out * τ g))
  rw [hmul, galoisIntertwiner_right_inv D σ k K_L hK_symm hf _ hconj]
  change galoisWeightMap σ k (f (τ.symm x * (v.out * g))) = galoisWeightMap σ k (f (τ.symm (x * (τ v.out * τ g))))
  rw [map_mul, map_mul, τ.symm_apply_apply, τ.symm_apply_apply]

/-- `galoisAdelic D σ` carries `diagAtPlace w (φ_L w) a b` to the corresponding diagonal element at
`w' = w.comap σ.symm` via `New.locMap σ`. -/
theorem galoisAdelic_diagAtPlace (D : QuatAlg F) (σ : L ≃ₐ[F] L)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (w : New.FinPlace L) (a b : (New.LocField w)ˣ)
    (hw' : New.FinPlace.comap σ.toRingHom (New.FinPlace.comap σ.symm.toRingHom w) = w) :
    let D_L := baseChangeQuat D L
    let φ_L := fun w₀ : New.FinPlace L ↦ baseChangeFinSplit D rfl (φ (w₀.below F))
    let w' := New.FinPlace.comap σ.symm.toRingHom w
    galoisAdelic D σ (D_L.diagAtPlace w (φ_L w) a b) =
      D_L.diagAtPlace w' (φ_L w') (Units.map (New.locMap σ.toRingHom hw').toMonoidHom a)
        (Units.map (New.locMap σ.toRingHom hw').toMonoidHom b) := by
  intro D_L φ_L w'; let f_loc := New.locMap σ.toRingHom hw'
  let q : (D_L.atFinPlace w)ˣ := Units.map (φ_L w).symm.toMonoidHom (TauCeti.diagGL ![a, b])
  let q' : (D_L.atFinPlace w')ˣ := Units.map (φ_L w').symm.toMonoidHom
    (TauCeti.diagGL ![Units.map f_loc.toMonoidHom a, Units.map f_loc.toMonoidHom b])
  have hq' : q'.val = ⟨f_loc q.val.re, f_loc q.val.imI, f_loc q.val.imJ, f_loc q.val.imK⟩ := by
    apply (φ_L w').injective; dsimp only [φ_L, q', q]
    rw [← baseChangeFinSplit_map_locMap D σ φ hw', Units.coe_map, Units.coe_map]
    erw [(φ_L w').apply_symm_apply, (φ_L w).apply_symm_apply]
    refine Matrix.ext fun i j ↦ ?_; simp only [Matrix.map_apply, TauCeti.diagGL_coe, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
    · change (Units.map f_loc.toMonoidHom a).val = _; rw [Units.coe_map]; rfl
    · exact (map_zero _).symm
    · exact (map_zero _).symm
    · change (Units.map f_loc.toMonoidHom b).val = _; rw [Units.coe_map]; rfl
  have hw'' : New.FinPlace.comap (σ : L →+* L) w' = w := hw'
  have hne : ∀ w₀ : New.FinPlace L, w₀ ≠ w' → New.FinPlace.comap (σ : L →+* L) w₀ ≠ w :=
    fun w₀ hw₀ h ↦ hw₀ (by dsimp only [w']; rw [← h]; exact (comap_symm_comap σ.symm w₀).symm)
  have hsingle (c₁ : New.LocField w) (c₂ : New.LocField w') (hc : f_loc c₁ = c₂) :
      New.adeleMap (σ : L →+* L) (New.singleAdele w c₁) = New.singleAdele w' c₂ := by
    ext1 w₀; by_cases hw₀ : w₀ = w'
    · subst hw₀; rw [New.adeleMap_apply (σ : L →+* L) hw'']; simp; convert hc; rfl
    · rw [New.adeleMap_apply (σ : L →+* L) rfl]; simp [hne w₀ hw₀, hw₀]
  apply Units.ext; refine QuaternionAlgebra.ext ?_ (hsingle q.val.imI q'.val.imI (by simp [hq']))
    (hsingle q.val.imJ q'.val.imJ (by simp [hq'])) (hsingle q.val.imK q'.val.imK (by simp [hq']))
  change New.adeleMap (σ : L →+* L) (1 + New.singleAdele w (q.val.re - 1)) = 1 + New.singleAdele w' (q'.val.re - 1)
  rw [map_add, map_one, hsingle (q.val.re - 1) (q'.val.re - 1) (by simp only [hq']; rw [map_sub, map_one])]

private lemma quatHeckeOp_conj_uniformizer [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal L] (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_iff : ∀ u, u ∈ K_L ↔ galoisAdelic D σ u ∈ K_L)
    (hfin : ∀ g : (baseChangeQuat D L).QuatAdelic, Finite (DoubleCoset.DecompQuotient K_L K_L g))
    (w w' : New.FinPlace L) (hw'_eq : New.FinPlace.comap σ.symm.toRingHom w = w')
    (hunit : ∀ u₀ : (New.LocInt w')ˣ, (baseChangeQuat D L).diagAtPlace w'
        (baseChangeFinSplit D rfl (φ (w'.below F))) (Units.map (New.LocInt w').subtype.toMonoidHom u₀) 1 ∈ K_L)
    {f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)} (hf : ∀ u ∈ K_L, ∀ x, f (x * u) = f x) :
    let D_L := baseChangeQuat D L; let φ_L := fun w₀ : New.FinPlace L ↦ baseChangeFinSplit D rfl (φ (w₀.below F))
    galoisIntertwiner D σ k (quatHeckeOp (D_L.diagAtPlace w (φ_L w) (New.uniformizer w) 1) K_L f) =
      quatHeckeOp (D_L.diagAtPlace w' (φ_L w') (New.uniformizer w') 1) K_L (galoisIntertwiner D σ k f) := by
  intro D_L φ_L; subst hw'_eq; have hw' := comap_symm_comap σ w
  rw [galoisIntertwiner_quatHeckeOp D σ k K_L hK_iff _ (hfin _) hf,
    galoisAdelic_diagAtPlace D σ φ w (New.uniformizer w) 1 hw', map_one]
  set w₁ := New.FinPlace.comap σ.symm.toRingHom w
  set ϖ' : (New.LocField w₁)ˣ := Units.map (New.locMap σ.toRingHom hw').toMonoidHom (New.uniformizer w)
  let u₀ : (New.LocField w₁)ˣ := ϖ' * (New.uniformizer w₁)⁻¹
  have hu₀_val : Valued.v u₀.val = 1 := by
    have hv_map : Valued.v ϖ'.val = Valued.v (New.uniformizer w).val := by
      dsimp only [ϖ']; rw [Units.coe_map]
      exact New.v_locMap_eq_of_surjective σ.toRingHom hw' σ.surjective (New.uniformizer w).val
    simp [u₀, Valuation.map_mul, hv_map, Units.val_inv_eq_inv_val, map_inv₀, ← WithZero.exp_add]
  let u₀_int : (New.LocInt w₁)ˣ := ⟨⟨u₀.val, hu₀_val.le⟩,
    ⟨(u₀⁻¹).val, show Valued.v (u₀⁻¹).val ≤ 1 by simp [Units.val_inv_eq_inv_val, hu₀_val]⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  rw [show D_L.diagAtPlace w₁ (φ_L w₁) ϖ' 1 =
      D_L.diagAtPlace w₁ (φ_L w₁) u₀ 1 * D_L.diagAtPlace w₁ (φ_L w₁) (New.uniformizer w₁) 1 by
    simp only [QuatAlg.diagAtPlace, ← map_mul]; congr 2
    rw [show ![u₀, 1] * ![New.uniformizer w₁, 1] = ![ϖ', 1] by ext i; fin_cases i <;> simp [u₀]]]
  exact quatHeckeOp_mul_left_mem D_L K_L (hunit u₀_int) (hfin _)
    (galoisIntertwiner_right_inv D σ k K_L (symm_mem_of_iff D σ K_L hK_iff) hf)

/-- At a place `w` whose conjugate `w' = w.comap σ.symm` has maximal compact level in `K_L`,
`I_σ ∘ T_w = T_{w'} ∘ I_σ` on right-`K_L`-invariant functions. -/
theorem galoisIntertwiner_quatHeckeT [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_iff : ∀ u, u ∈ K_L ↔ galoisAdelic D σ u ∈ K_L)
    (hfin : ∀ g : (baseChangeQuat D L).QuatAdelic, Finite (DoubleCoset.DecompQuotient K_L K_L g))
    (w : New.FinPlace L)
    (hmax : IsMaximalCompactAt (baseChangeQuat D L) K_L (New.FinPlace.comap σ.symm.toRingHom w)
      (baseChangeFinSplit D rfl (φ ((New.FinPlace.comap σ.symm.toRingHom w).below F))))
    {f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)}
    (hf : ∀ u ∈ K_L, ∀ x, f (x * u) = f x) :
    let D_L := baseChangeQuat D L
    let φ_L := fun w₀ : New.FinPlace L ↦ baseChangeFinSplit D rfl (φ (w₀.below F))
    let w' := New.FinPlace.comap σ.symm.toRingHom w
    galoisIntertwiner D σ k (quatHeckeT D_L w (φ_L w) K_L f) =
      quatHeckeT D_L w' (φ_L w') K_L (galoisIntertwiner D σ k f) := by
  refine quatHeckeOp_conj_uniformizer D σ k φ K_L hK_iff hfin w _ rfl (fun u₀ ↦ ?_) hf
  simpa only [QuatAlg.diagAtPlace, diagGL_map_locInt] using hmax.1 (TauCeti.diagGL ![u₀, 1])

/-- At a `σ`-fixed place `w` with local level `locK1 w r`, `galoisIntertwiner D σ k` commutes with
`quatHeckeU` on right-`K_L`-invariant functions. -/
theorem galoisIntertwiner_quatHeckeU [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_iff : ∀ u, u ∈ K_L ↔ galoisAdelic D σ u ∈ K_L)
    (hfin : ∀ g : (baseChangeQuat D L).QuatAdelic, Finite (DoubleCoset.DecompQuotient K_L K_L g))
    (w : New.FinPlace L) (hw_fix : New.FinPlace.comap σ.symm.toRingHom w = w) (r : ℕ)
    (hlev : IsLocalLevelAt (baseChangeQuat D L) K_L w
      (baseChangeFinSplit D rfl (φ (w.below F))) (locK1 w r))
    {f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)}
    (hf : ∀ u ∈ K_L, ∀ x, f (x * u) = f x) :
    let D_L := baseChangeQuat D L
    let φ_L := baseChangeFinSplit D rfl (φ (w.below F))
    galoisIntertwiner D σ k (quatHeckeU D_L w φ_L K_L f) =
      quatHeckeU D_L w φ_L K_L (galoisIntertwiner D σ k f) := by
  refine quatHeckeOp_conj_uniformizer D σ k φ K_L hK_iff hfin w w hw_fix (fun u₀ ↦ ?_) hf
  refine hlev.1 _ ⟨⟨TauCeti.diagGL ![u₀, 1], diagGL_map_locInt w u₀, ?_⟩, ?_⟩ <;> simp

end GaloisOps

end Lib.HilbertGalois.BaseChange
