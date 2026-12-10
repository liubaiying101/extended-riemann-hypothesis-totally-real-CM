module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DCoboundaryBase
public import Lib.AlgebraicGeometry.Degeneration.BLExtendBaseChange
public import Lib.AlgebraicGeometry.Degeneration.UnitTorusSpecHom
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Helpers for `UniformizationCore`: DVR base-change transfer, `evalFirstFactor`, and `isoTowerToE`. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology MonoidalCategory

namespace Lib.AlgebraicGeometry.Degeneration
section DVRTransfer

instance instCharZeroDVRFrac {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] [CharZero E] : CharZero (DVRFrac V E) :=
  RingHom.charZero (WithVal.equiv (dvrValuation V E)).toRingHom

/-- Scheme morphism `Spec (DVRFrac V E) ⟶ Spec E` induced by `WithVal.equiv`. -/
def sKE (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field E] [Algebra V E] [IsFractionRing V E] :
    Spec (CommRingCat.of (DVRFrac V E)) ⟶ Spec (CommRingCat.of E) :=
  Spec.map (CommRingCat.ofHom (WithVal.equiv (dvrValuation V E)).symm.toRingHom)

theorem sKE_comp_algebraMap (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] : sKE V E ≫ Spec.algebraMap V E = Spec.algebraMap V (DVRFrac V E) := by
  dsimp only [sKE, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

/-- Equivalence between `T`-points of `genericFiberDVRFrac V E 𝒜` and `(T.hom ≫ sKE)`-points of `𝒜_E`. -/
def dvrFracPointEquiv (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field E] [Algebra V E]
    [IsFractionRing V E] (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] (T : Over (Spec (CommRingCat.of (DVRFrac V E)))) :
    (T ⟶ genericFiberDVRFrac V E 𝒜) ≃* (Over.mk (T.hom ≫ sKE V E) ⟶ (Over.pullback (Spec.algebraMap V E)).obj 𝒜) :=
  let T_E : Over (Spec (CommRingCat.of E)) := Over.mk (T.hom ≫ sKE V E)
  let e_dom : (Over.map (Spec.algebraMap V E)).obj T_E ≅ (Over.map (Spec.algebraMap V (DVRFrac V E))).obj T :=
    Over.isoMk (Iso.refl T.left) (by dsimp [T_E]; rw [Category.id_comp, Category.assoc, sKE_comp_algebraMap])
  let mid : ((Over.map (Spec.algebraMap V (DVRFrac V E))).obj T ⟶ 𝒜) ≃*
      ((Over.map (Spec.algebraMap V E)).obj T_E ⟶ 𝒜) :=
    { toFun := (e_dom.hom ≫ ·), invFun := (e_dom.inv ≫ ·)
      left_inv := fun p ↦ by dsimp; rw [← Category.assoc, e_dom.inv_hom_id, Category.id_comp]
      right_inv := fun q ↦ by dsimp; rw [← Category.assoc, e_dom.hom_inv_id, Category.id_comp]
      map_mul' := fun p q ↦ by
        change e_dom.hom ≫ (CartesianMonoidalCategory.lift p q ≫ μ[𝒜]) =
          CartesianMonoidalCategory.lift (e_dom.hom ≫ p) (e_dom.hom ≫ q) ≫ μ[𝒜]
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift] }
  (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap V (DVRFrac V E)) (Grp.mk 𝒜) T).trans
    (mid.trans (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap V E) (Grp.mk 𝒜) T_E).symm)

theorem dvrFracPointEquiv_apply_left (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜]
    (T : Over (Spec (CommRingCat.of (DVRFrac V E)))) (p : T ⟶ genericFiberDVRFrac V E 𝒜) :
    (dvrFracPointEquiv V E 𝒜 T p).left = p.left ≫ (genericFiberDVRFracIsoE V E 𝒜).hom := by
  apply Limits.pullback.hom_ext
  · have h1 : (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap V E) (Grp.mk 𝒜)
        (Over.mk (T.hom ≫ sKE V E)) (dvrFracPointEquiv V E 𝒜 T p)).left =
        (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap V (DVRFrac V E)) (Grp.mk 𝒜) T p).left := by
      change (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap V E) (Grp.mk 𝒜)
        (Over.mk (T.hom ≫ sKE V E)) ((TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap V E) (Grp.mk 𝒜)
          (Over.mk (T.hom ≫ sKE V E))).symm _)).left = _
      rw [MulEquiv.apply_symm_apply]; exact Category.id_comp _
    exact (((TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left (Spec.algebraMap V E) (Grp.mk 𝒜)
        (Over.mk (T.hom ≫ sKE V E)) (dvrFracPointEquiv V E 𝒜 T p)).symm.trans h1).trans
      (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left (Spec.algebraMap V (DVRFrac V E))
        (Grp.mk 𝒜) T p)).trans (by
          rw [Category.assoc, show (genericFiberDVRFracIsoE V E 𝒜).hom ≫
            Limits.pullback.fst 𝒜.hom (Spec.algebraMap V E) =
            Limits.pullback.fst 𝒜.hom (Spec.algebraMap V (DVRFrac V E)) from Limits.pullback.lift_fst _ _ _]; rfl)
  · change (dvrFracPointEquiv V E 𝒜 T p).left ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom = _
    rw [Over.w (dvrFracPointEquiv V E 𝒜 T p), Category.assoc,
      show (genericFiberDVRFracIsoE V E 𝒜).hom ≫ Limits.pullback.snd 𝒜.hom (Spec.algebraMap V E) =
        (genericFiberDVRFrac V E 𝒜).hom ≫ sKE V E from Limits.pullback.lift_snd _ _ _,
      ← Category.assoc, Over.w p]; rfl

theorem isCommMonObj_genericFiberDVRFrac {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)] :
    IsCommMonObj (genericFiberDVRFrac V E 𝒜) := by
  rw [isCommMonObj_iff_isMulCommutative]; intro T
  exact ⟨⟨fun p q ↦ (dvrFracPointEquiv V E 𝒜 T).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

theorem smoothOfRelativeDimension_genericFiberDVRFrac {V E : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field E] [Algebra V E] [IsFractionRing V E] {g : ℕ}
    (𝒜 : Over (Spec (CommRingCat.of V)))
    [SmoothOfRelativeDimension g ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom] :
    SmoothOfRelativeDimension g (genericFiberDVRFrac V E 𝒜).hom :=
  (AlgebraicGeometry.smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback
    (isPullback_genericFiberDVRFracIsoE_hom V E 𝒜) inferInstance

theorem parallelogramLaw_genericFiberDVRFrac {V E κ : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field E] [Algebra V E] [IsFractionRing V E]
    (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] (L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left κ)
    (hpar_E : ∀ ⦃T : Over (Spec (CommRingCat.of E))⦄ (x y : T ⟶ (Over.pullback (Spec.algebraMap V E)).obj 𝒜),
      L_E.picClass.pull (x * y).left + L_E.picClass.pull (x * y⁻¹).left +
        2 • L_E.picClass.pull (1 : T ⟶ (Over.pullback (Spec.algebraMap V E)).obj 𝒜).left =
      2 • (L_E.picClass.pull x.left + L_E.picClass.pull y.left)) :
    ∀ ⦃T : Over (Spec (CommRingCat.of (DVRFrac V E)))⦄ (x y : T ⟶ genericFiberDVRFrac V E 𝒜),
      (L_E.pull (genericFiberDVRFracIsoE V E 𝒜).hom).picClass.pull (x * y).left +
        (L_E.pull (genericFiberDVRFracIsoE V E 𝒜).hom).picClass.pull (x * y⁻¹).left +
        2 • (L_E.pull (genericFiberDVRFracIsoE V E 𝒜).hom).picClass.pull (1 : T ⟶ genericFiberDVRFrac V E 𝒜).left =
      2 • ((L_E.pull (genericFiberDVRFracIsoE V E 𝒜).hom).picClass.pull x.left +
        (L_E.pull (genericFiberDVRFracIsoE V E 𝒜).hom).picClass.pull y.left) := by
  intro T x y; let Φ := dvrFracPointEquiv V E 𝒜 T
  have hpull (z : T ⟶ genericFiberDVRFrac V E 𝒜) :
      (L_E.pull (genericFiberDVRFracIsoE V E 𝒜).hom).picClass.pull z.left = L_E.picClass.pull (Φ z).left := by
    rw [← New.Pic.pull_picClass, ← New.Pic.pull_comp, dvrFracPointEquiv_apply_left]
  rw [hpull (x * y), hpull (x * y⁻¹), hpull 1, hpull x, hpull y, map_mul, map_mul, map_inv, map_one]
  exact hpar_E (Φ x) (Φ y)

end DVRTransfer
section PolyannulusHelpers

theorem isValueGroupRadii_symmBox {K : Type*} [NormedField K] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (g N : ℕ)
    (hπ : ∃ π₀ : Kˣ, ‖(π₀ : K)‖ = q) : IsValueGroupRadii K (symmBox q hq0 hq1 g N) := by
  obtain ⟨π₀, hπ₀⟩ := hπ; exact isValueGroupRadii_pow (symmBox q hq0 hq1 g N) π₀.ne_zero (N : ℤ)
    (fun _ ↦ by simp [symmBox, boxRadii, hπ₀]) (fun _ ↦ by simp [symmBox, boxRadii, hπ₀])

theorem unitBox_zero_le_symmBox {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (g N : ℕ) (hN : 1 ≤ N) :
    unitBox q hq0 hq1 (0 : Fin g → ℤ) ≤ symmBox q hq0 hq1 g N :=
  boxRadii_le_boxRadii (fun _ ↦ by change (0 : ℤ) + 1 ≤ (N : ℤ); omega) (fun _ ↦ by change -(N : ℤ) ≤ 0; omega)

lemma evalFirstFactor_term_le {K : Type*} [NormedField K]
    {g : ℕ} {r_h r_t : PolyannulusRadii g} (ht_h : r_t ≤ r_h)
    (x : Fin g → Kˣ) (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i)
    (f : Polyannulus K (g + g) (r_h.append r_h)) (m n : Fin g → ℤ) :
    ‖f.coeff (Fin.append m n) * (evalChar m x).val‖ * polyannulusWeight r_t.ρ r_t.R n ≤
      ‖f.coeff (Fin.append m n)‖ * polyannulusWeight (r_h.append r_h).ρ (r_h.append r_h).R (Fin.append m n) := by
  have hw : polyannulusWeight r_h.ρ r_h.R m * polyannulusWeight r_t.ρ r_t.R n ≤
      polyannulusWeight (r_h.append r_h).ρ (r_h.append r_h).R (Fin.append m n) := by
    rw [polyannulusWeight_append]
    exact mul_le_mul_of_nonneg_left (polyannulusWeight_mono r_h.pos (fun i ↦ (ht_h i).1) r_t.le (fun i ↦ (ht_h i).2) n)
      (polyannulusWeight_pos r_h.pos r_h.le m).le
  rw [norm_mul, norm_coe_evalChar, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (prod_zpow_le_polyannulusWeight r_h.pos hx m)
      (polyannulusWeight_pos r_t.pos r_t.le n).le).trans hw) (norm_nonneg _)

lemma evalFirstFactor_summable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {r_h : PolyannulusRadii g} (x : Fin g → Kˣ) (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i)
    (f : Polyannulus K (g + g) (r_h.append r_h)) (n : Fin g → ℤ) :
    Summable fun m : Fin g → ℤ ↦ f.coeff (Fin.append m n) * (evalChar m x).val :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    have hinj : Function.Injective (fun m : Fin g → ℤ ↦ Fin.append m n) := fun _ _ h ↦ (append_eq_append_iff.mp h).1
    have hw_n : 0 < polyannulusWeight r_h.ρ r_h.R n := polyannulusWeight_pos r_h.pos r_h.le n
    have h0 := (f.tendsto_zero.comp hinj.tendsto_cofinite).congr fun m ↦ by
      change ‖f.coeff (Fin.append m n)‖ * polyannulusWeight (r_h.append r_h).ρ (r_h.append r_h).R (Fin.append m n) = _
      rw [polyannulusWeight_append]
    have hbound : Tendsto (fun m : Fin g → ℤ ↦ ‖f.coeff (Fin.append m n)‖ * polyannulusWeight r_h.ρ r_h.R m) cofinite (𝓝 0) := by
      simpa only [zero_div] using (h0.div_const (polyannulusWeight r_h.ρ r_h.R n)).congr fun m ↦ by
        rw [← mul_assoc, mul_div_cancel_right₀ _ hw_n.ne']
    refine squeeze_zero_norm (fun m ↦ ?_) hbound
    rw [norm_mul, norm_coe_evalChar]
    exact mul_le_mul_of_nonneg_left (prod_zpow_le_polyannulusWeight r_h.pos hx m) (norm_nonneg _)

def evalFirstFactorToF {K : Type*} [NormedField K] [IsUltrametricDist K]
    {g : ℕ} {r_h r_t : PolyannulusRadii g} (ht_h : r_t ≤ r_h) (x : Fin g → Kˣ)
    (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i) (f : Polyannulus K (g + g) (r_h.append r_h)) :
    Polyannulus K g r_t :=
  ⟨fun n ↦ ∑' m : Fin g → ℤ, f.coeff (Fin.append m n) * (evalChar m x).val,
   Metric.tendsto_nhds.mpr fun ε hε ↦ by
     have hfin := f.finite_norm_coeff_mul_weight_ge (half_pos hε)
     filter_upwards [(hfin.toFinset.image (fun p j ↦ p (Fin.natAdd g j))).finite_toSet.compl_mem_cofinite] with n hn
     rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r_t.pos r_t.le n).le)]
     have hw_pos : 0 < polyannulusWeight r_t.ρ r_t.R n := polyannulusWeight_pos r_t.pos r_t.le n
     have hn_lt : ‖∑' m, f.coeff (Fin.append m n) * (evalChar m x).val‖ ≤ (ε / 2) / polyannulusWeight r_t.ρ r_t.R n :=
       IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg (half_pos hε).le hw_pos.le) fun m ↦
         (le_div_iff₀ hw_pos).mpr ((evalFirstFactor_term_le ht_h x hx f m n).trans (lt_of_not_ge fun hge ↦
           hn (Finset.mem_coe.mpr (Finset.mem_image.mpr
             ⟨Fin.append m n, hfin.mem_toFinset.mpr hge, funext fun j ↦ Fin.append_right m n j⟩))).le)
     exact (mul_le_mul_of_nonneg_right hn_lt hw_pos.le).trans_lt (by rw [div_mul_cancel₀ _ hw_pos.ne']; exact half_lt_self hε)⟩

lemma norm_evalFirstFactorToF_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {g : ℕ} {r_h r_t : PolyannulusRadii g} (ht_h : r_t ≤ r_h)
    (x : Fin g → Kˣ) (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i)
    (f : Polyannulus K (g + g) (r_h.append r_h)) : ‖evalFirstFactorToF ht_h x hx f‖ ≤ ‖f‖ :=
  Polyannulus.norm_le_iff.mpr fun n ↦ by
    have hw := polyannulusWeight_pos r_t.pos r_t.le n
    change ‖∑' m, f.coeff (Fin.append m n) * (evalChar m x).val‖ * polyannulusWeight r_t.ρ r_t.R n ≤ ‖f‖
    exact (le_div_iff₀ hw).mp <| IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg (norm_nonneg f) hw.le)
      fun m ↦ (le_div_iff₀ hw).mpr ((evalFirstFactor_term_le ht_h x hx f m n).trans
        (Polyannulus.norm_coeff_mul_weight_le f (Fin.append m n)))

lemma evalFirstFactorToF_monomial {K : Type*} [NormedField K] [IsUltrametricDist K]
    {g : ℕ} {r_h r_t : PolyannulusRadii g} (ht_h : r_t ≤ r_h) (x : Fin g → Kˣ)
    (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i) (a b : Fin g → ℤ) (c : K) :
    evalFirstFactorToF ht_h x hx (Polyannulus.monomial (r_h.append r_h) (Fin.append a b) c) =
      Polyannulus.monomial r_t b (c * (evalChar a x).val) := by
  ext n; change (∑' m : Fin g → ℤ, _ * (evalChar m x).val) = _
  by_cases hn : n = b
  · subst hn; simp [Polyannulus.monomial_coeff, append_eq_append_iff]
  · simp [Polyannulus.monomial_coeff, append_eq_append_iff, hn]

/-- Evaluates the first `g` variables of `Polyannulus K (g + g) (r_h.append r_h)` at `x`,
returning an element of `Polyannulus K g r_t` (`r_t ≤ r_h`). -/
def evalFirstFactor {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {r_h r_t : PolyannulusRadii g} (ht_h : r_t ≤ r_h)
    (x : Fin g → Kˣ) (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i) :
    Polyannulus K (g + g) (r_h.append r_h) →ₐ[K] Polyannulus K g r_t :=
  have hmon (p : Fin (g + g) → ℤ) (c : K) :
      evalFirstFactorToF ht_h x hx (Polyannulus.monomial (r_h.append r_h) p c) =
        Polyannulus.monomial r_t (fun j ↦ p (Fin.natAdd g j))
          (c * (evalChar (fun i ↦ p (Fin.castAdd g i)) x).val) := by
    obtain ⟨a, b, rfl⟩ := eq_append p
    convert evalFirstFactorToF_monomial ht_h x hx a b c using 2
    · ext j; exact Fin.append_right a b j
    · congr; funext i; exact Fin.append_left a b i
  Polyannulus.boundedAlgHom (evalFirstFactorToF ht_h x hx)
    (fun f h ↦ Polyannulus.ext fun n ↦ by
      simp only [evalFirstFactorToF, Polyannulus.add_coeff, add_mul]
      exact (evalFirstFactor_summable x hx f n).tsum_add (evalFirstFactor_summable x hx h n))
    (fun c f ↦ Polyannulus.ext fun n ↦ by
      simp only [evalFirstFactorToF, Polyannulus.smul_coeff, mul_assoc]
      exact ((evalFirstFactor_summable x hx f n).hasSum.mul_left c).tsum_eq)
    (norm_evalFirstFactorToF_le ht_h x hx)
    (by
      rw [← Polyannulus.monomial_zero_one, hmon]
      simp only [Pi.zero_apply, show (fun _ : Fin g ↦ (0 : ℤ)) = 0 from rfl, evalChar_zero, Units.val_one, mul_one]; rfl)
    (fun p₁ p₂ c₁ c₂ ↦ by
      obtain ⟨a₁, b₁, rfl⟩ := eq_append p₁; obtain ⟨a₂, b₂, rfl⟩ := eq_append p₂
      rw [Polyannulus.monomial_mul, hmon, hmon, hmon, Polyannulus.monomial_mul]
      refine congrArg₂ (Polyannulus.monomial r_t) (funext fun j ↦ by simp) ?_
      simp only [Fin.append_left, Pi.add_apply]
      rw [show (fun i ↦ a₁ i + a₂ i) = a₁ + a₂ from rfl, evalChar_add, Units.val_mul]; ring)

theorem evalFirstFactor_mulPullback {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {r_t r_h r_g : PolyannulusRadii g} (ht_h : r_t ≤ r_h) (hmul : r_h.mul r_h ≤ r_g)
    (x : Fin g → Kˣ) (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i)
    (h_sc_g : r_t.scaleUnits x ≤ r_g) :
    (evalFirstFactor ht_h x hx).comp ((Polyannulus.mulPullback r_h).comp (Polyannulus.restrict hmul)) =
      (Polyannulus.translate x r_t).toAlgHom.comp (Polyannulus.restrict h_sc_g) := by
  refine AlgHom.ext fun f ↦ eq_of_bounded_linear_monomial'
    ((evalFirstFactor ht_h x hx).comp ((Polyannulus.mulPullback r_h).comp (Polyannulus.restrict hmul))).toLinearMap
    ((Polyannulus.translate x r_t).toAlgHom.comp (Polyannulus.restrict h_sc_g)).toLinearMap
    (fun h ↦ (norm_evalFirstFactorToF_le ht_h x hx _).trans ((Polyannulus.norm_mulPullback_le r_h _).trans (Polyannulus.norm_restrict_le hmul h)))
    (fun h ↦ (Polyannulus.norm_translate x r_t _).le.trans (Polyannulus.norm_restrict_le h_sc_g h)) (fun m c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
  rw [show Polyannulus.restrict hmul (Polyannulus.monomial r_g m c) = Polyannulus.monomial (r_h.mul r_h) m c from rfl,
    show Polyannulus.restrict h_sc_g (Polyannulus.monomial r_g m c) = Polyannulus.monomial (r_t.scaleUnits x) m c from rfl,
    Polyannulus.mulPullback_monomial]
  change evalFirstFactorToF ht_h x hx _ = _
  rw [evalFirstFactorToF_monomial]
  ext n; change _ = (Polyannulus.translate x r_t (Polyannulus.monomial (r_t.scaleUnits x) m c)).coeff n
  simp only [Polyannulus.translate_coeff, Polyannulus.monomial_coeff]; split_ifs with hn <;> simp [hn]

theorem evalFirstFactor_inl {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {r_t r_h r_g : PolyannulusRadii g} (ht_h : r_t ≤ r_h) (hle : r_h ≤ r_g)
    (x : Fin g → Kˣ) (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i) :
    (evalFirstFactor ht_h x hx).comp ((Polyannulus.inl r_h r_h).comp (Polyannulus.restrict hle)) =
      (Algebra.ofId K (Polyannulus K g r_t)).comp
      (Polyannulus.eval r_g x (fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩)) := by
  refine AlgHom.ext fun f ↦ eq_of_bounded_linear_monomial'
    ((evalFirstFactor ht_h x hx).comp ((Polyannulus.inl r_h r_h).comp (Polyannulus.restrict hle))).toLinearMap
    ((Algebra.ofId K (Polyannulus K g r_t)).comp
      (Polyannulus.eval r_g x (fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩))).toLinearMap
    (fun h ↦ (norm_evalFirstFactorToF_le ht_h x hx _).trans ((Polyannulus.norm_inl_le r_h r_h _).trans (Polyannulus.norm_restrict_le hle h)))
    (fun h ↦ by
      dsimp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.ofId_apply]
      rw [Polyannulus.algebraMap_eq_monomial, Polyannulus.norm_monomial, polyannulusWeight_zero, mul_one]
      exact Polyannulus.norm_eval_le r_g x _ h) (fun m c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Polyannulus.eval_monomial]
  have hres : Polyannulus.restrict hle (Polyannulus.monomial r_g m c) = Polyannulus.monomial r_h m c := rfl
  rw [hres, Polyannulus.inl_monomial]
  change evalFirstFactorToF ht_h x hx _ = algebraMap K (Polyannulus K g r_t) (algebraMap K K c * (evalChar m x).val)
  rw [evalFirstFactorToF_monomial, Polyannulus.algebraMap_eq_monomial]; rfl

theorem evalFirstFactor_inr {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {r_t r_h r_g : PolyannulusRadii g} (ht_h : r_t ≤ r_h) (hle : r_h ≤ r_g)
    (x : Fin g → Kˣ) (hx : ∀ i, r_h.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_h.R i) :
    (evalFirstFactor ht_h x hx).comp ((Polyannulus.inr r_h r_h).comp (Polyannulus.restrict hle)) =
      Polyannulus.restrict (ht_h.trans hle) := by
  refine AlgHom.ext fun f ↦ eq_of_bounded_linear_monomial'
    ((evalFirstFactor ht_h x hx).comp ((Polyannulus.inr r_h r_h).comp (Polyannulus.restrict hle))).toLinearMap
    (Polyannulus.restrict (ht_h.trans hle)).toLinearMap
    (fun h ↦ (norm_evalFirstFactorToF_le ht_h x hx _).trans ((Polyannulus.norm_inr_le r_h r_h _).trans (Polyannulus.norm_restrict_le hle h)))
    (fun h ↦ Polyannulus.norm_restrict_le (ht_h.trans hle) h) (fun n c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
  rw [show Polyannulus.restrict hle (Polyannulus.monomial r_g n c) = Polyannulus.monomial r_h n c from rfl,
    Polyannulus.inr_monomial]
  change evalFirstFactorToF ht_h x hx _ = Polyannulus.monomial r_t n c
  rw [evalFirstFactorToF_monomial, evalChar_zero, Units.val_one, mul_one]

end PolyannulusHelpers
section TowerIso

private def grpPullbackComp {X Y Z : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z} {d : X ⟶ Z} (h : a ≫ b = d) (G : Over Z) [GrpObj G] :
    (Over.pullback a).mapGrp.obj ((Over.pullback b).mapGrp.obj (Grp.mk G)) ≅ (Over.pullback d).mapGrp.obj (Grp.mk G) :=
  (Functor.mapGrpCompIso.symm ≪≫ Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq h)).app (Grp.mk G)

private lemma grpPullbackComp_hom {X Y Z : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z} {d : X ⟶ Z} (h : a ≫ b = d) (G : Over Z)
    [GrpObj G] : (grpPullbackComp h G).hom.hom.hom = (Over.pullbackCompIsoOfEq h).hom.app G := by
  simp only [grpPullbackComp, Iso.app_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Grp.comp', Mon.comp_hom',
    Functor.mapGrpCompIso_inv_app_hom_hom, Functor.mapGrpNatIso_hom_app_hom_hom]; exact Category.id_comp _

private lemma grpPullbackComp_inv {X Y Z : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z} {d : X ⟶ Z} (h : a ≫ b = d) (G : Over Z)
    [GrpObj G] : (grpPullbackComp h G).inv.hom.hom = (Over.pullbackCompIsoOfEq h).inv.app G := by
  simp only [grpPullbackComp, Iso.app_inv, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Grp.comp', Mon.comp_hom',
    Functor.mapGrpCompIso_hom_app_hom_hom, Functor.mapGrpNatIso_inv_app_hom_hom]; exact Category.comp_id _

lemma hspec_tower {V E K₁ E₁ F₁ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] [Field K₁] [Algebra (DVRFrac V E) K₁]
    [Field E₁] [Algebra K₁ E₁] [Field F₁] [Algebra E₁ F₁] [Algebra E F₁]
    (hAlgCompat : ∀ c : E, algebraMap E F₁ c =
      algebraMap E₁ F₁ (algebraMap K₁ E₁ (algebraMap (DVRFrac V E) K₁ ((WithVal.equiv (dvrValuation V E)).symm c)))) :
    ((Spec.algebraMap E₁ F₁ ≫ Spec.algebraMap K₁ E₁) ≫ Spec.algebraMap (DVRFrac V E) K₁) ≫ sKE V E = Spec.algebraMap E F₁ := by
  dsimp only [Spec.algebraMap, sKE]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact (RingHom.ext hAlgCompat).symm

/-- Isomorphism between the 3-step tower pullback over `K → K₁ → E₁ → F₁` and `𝒜_{F₁}` (`K = DVRFrac V E`). -/
def isoTowerToE {V E K₁ E₁ F₁ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] (𝒜 : Over (Spec (CommRingCat.of V)))
    [Field K₁] [Algebra (DVRFrac V E) K₁] [Field E₁] [Algebra K₁ E₁] [Field F₁] [Algebra E₁ F₁] [Algebra E F₁]
    (hAlgCompat : ∀ c : E, algebraMap E F₁ c =
      algebraMap E₁ F₁ (algebraMap K₁ E₁ (algebraMap (DVRFrac V E) K₁ ((WithVal.equiv (dvrValuation V E)).symm c)))) :
    (Over.pullback (Spec.algebraMap E₁ F₁)).obj ((Over.pullback (Spec.algebraMap K₁ E₁)).obj
      ((Over.pullback (Spec.algebraMap (DVRFrac V E) K₁)).obj (genericFiberDVRFrac V E 𝒜))) ≅
      (Over.pullback (Spec.algebraMap E F₁)).obj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜) :=
  ((Over.pullbackCompIsoOfEq rfl).app _).trans <| ((Over.pullbackCompIsoOfEq rfl).app _).trans <|
    ((Over.pullback _).mapIso ((Over.pullbackCompIsoOfEq (sKE_comp_algebraMap V E)).app 𝒜).symm).trans
      ((Over.pullbackCompIsoOfEq (hspec_tower hAlgCompat)).app _)

theorem isMonHom_isoTowerToE_hom {V E K₁ E₁ F₁ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜]
    [Field K₁] [Algebra (DVRFrac V E) K₁] [Field E₁] [Algebra K₁ E₁] [Field F₁] [Algebra E₁ F₁] [Algebra E F₁]
    (hAlgCompat : ∀ c : E, algebraMap E F₁ c =
      algebraMap E₁ F₁ (algebraMap K₁ E₁ (algebraMap (DVRFrac V E) K₁ ((WithVal.equiv (dvrValuation V E)).symm c)))) :
    IsMonHom (isoTowerToE 𝒜 hAlgCompat).hom := by
  let d₁ := (Spec.algebraMap E₁ F₁ ≫ Spec.algebraMap K₁ E₁) ≫ Spec.algebraMap (DVRFrac V E) K₁
  let g1 := grpPullbackComp (a := Spec.algebraMap E₁ F₁) (b := Spec.algebraMap K₁ E₁) rfl
    ((Over.pullback (Spec.algebraMap (DVRFrac V E) K₁)).obj (genericFiberDVRFrac V E 𝒜))
  let g2 := grpPullbackComp (a := Spec.algebraMap E₁ F₁ ≫ Spec.algebraMap K₁ E₁)
    (b := Spec.algebraMap (DVRFrac V E) K₁) rfl (genericFiberDVRFrac V E 𝒜)
  let g0 := grpPullbackComp (sKE_comp_algebraMap V E) 𝒜
  let g4 := grpPullbackComp (a := d₁) (b := sKE V E) (hspec_tower hAlgCompat) ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)
  let g := g1 ≪≫ g2 ≪≫ (Over.pullback d₁).mapGrp.mapIso g0.symm ≪≫ g4
  have hg : g.hom.hom.hom = (isoTowerToE 𝒜 hAlgCompat).hom := by
    change g1.hom.hom.hom ≫ g2.hom.hom.hom ≫ (Over.pullback d₁).map g0.inv.hom.hom ≫ g4.hom.hom.hom = _
    rw [grpPullbackComp_hom, grpPullbackComp_hom, grpPullbackComp_hom, grpPullbackComp_inv]
    simp only [d₁, isoTowerToE, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]; rfl
  rw [← hg]; exact g.hom.hom.isMonHom_hom
theorem isoTowerToE_hom_left_fst {V E K₁ E₁ F₁ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] (𝒜 : Over (Spec (CommRingCat.of V)))
    [Field K₁] [Algebra (DVRFrac V E) K₁] [Field E₁] [Algebra K₁ E₁] [Field F₁] [Algebra E₁ F₁] [Algebra E F₁]
    (hAlgCompat : ∀ c : E, algebraMap E F₁ c =
      algebraMap E₁ F₁ (algebraMap K₁ E₁ (algebraMap (DVRFrac V E) K₁ ((WithVal.equiv (dvrValuation V E)).symm c)))) :
    ((isoTowerToE 𝒜 hAlgCompat).hom.left ≫ Limits.pullback.fst ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom (Spec.algebraMap E F₁)) =
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap K₁ E₁)).obj
        ((Over.pullback (Spec.algebraMap (DVRFrac V E) K₁)).obj (genericFiberDVRFrac V E 𝒜))).hom (Spec.algebraMap E₁ F₁) ≫
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap (DVRFrac V E) K₁)).obj
        (genericFiberDVRFrac V E 𝒜)).hom (Spec.algebraMap K₁ E₁) ≫
      Limits.pullback.fst (genericFiberDVRFrac V E 𝒜).hom (Spec.algebraMap (DVRFrac V E) K₁) ≫
      (genericFiberDVRFracIsoE V E 𝒜).hom := by
  have he0_fst : ((Over.pullbackCompIsoOfEq (sKE_comp_algebraMap V E)).app 𝒜).symm.hom.left ≫
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom (sKE V E) =
      (genericFiberDVRFracIsoE V E 𝒜).hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Iso.symm_hom]
      exact (Over.pullbackCompIsoOfEq_inv_app_left_fst_fst (sKE_comp_algebraMap V E) 𝒜).trans (Limits.pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, Iso.symm_hom]
      change ((Over.pullbackCompIsoOfEq (sKE_comp_algebraMap V E)).app 𝒜).inv.left ≫
          (Limits.pullback.fst ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom (sKE V E) ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom) = _
      rw [Limits.pullback.condition, ← Category.assoc]; erw [Over.w ((Over.pullbackCompIsoOfEq (sKE_comp_algebraMap V E)).app 𝒜).inv]
      exact (Limits.pullback.lift_snd _ _ _).symm
  dsimp only [isoTowerToE, Iso.trans_hom, Over.comp_left, Functor.mapIso_hom]
  rw [Iso.app_hom, Iso.app_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  let A_K := genericFiberDVRFrac V E 𝒜
  let d₁ := (Spec.algebraMap E₁ F₁ ≫ Spec.algebraMap K₁ E₁) ≫ Spec.algebraMap (DVRFrac V E) K₁
  have h1 := Over.pullbackCompIsoOfEq_hom_app_left_fst (a := d₁) (b := sKE V E)
    (hspec_tower hAlgCompat) ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)
  have h3 := Over.pullbackCompIsoOfEq_hom_app_left_fst (a := Spec.algebraMap E₁ F₁) (b := Spec.algebraMap K₁ E₁) rfl
    ((Over.pullback (Spec.algebraMap (DVRFrac V E) K₁)).obj A_K)
  have h34 : (((Over.pullback d₁).map ((Over.pullbackCompIsoOfEq (sKE_comp_algebraMap V E)).inv.app 𝒜)).left ≫
      ((Over.pullbackCompIsoOfEq (hspec_tower hAlgCompat)).hom.app ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)).left) ≫
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom (Spec.algebraMap E F₁) =
      Limits.pullback.fst A_K.hom d₁ ≫ (genericFiberDVRFracIsoE V E 𝒜).hom := by
    have hm : ((Over.pullback d₁).map ((Over.pullbackCompIsoOfEq (sKE_comp_algebraMap V E)).inv.app 𝒜)).left ≫
        Limits.pullback.fst (Limits.pullback.snd ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom (sKE V E)) d₁ =
        Limits.pullback.fst A_K.hom d₁ ≫ ((Over.pullbackCompIsoOfEq (sKE_comp_algebraMap V E)).inv.app 𝒜).left := by
      simp [Over.pullback_map_left]; rfl
    rw [Category.assoc, h1, ← Category.assoc, hm, Category.assoc, ← Iso.app_inv, ← Iso.symm_hom, he0_fst]
  have h2a : ((Over.pullbackCompIsoOfEq (rfl : (Spec.algebraMap E₁ F₁ ≫ Spec.algebraMap K₁ E₁) ≫
        Spec.algebraMap (DVRFrac V E) K₁ = d₁)).hom.app A_K).left ≫
      Limits.pullback.fst A_K.hom d₁ ≫ (genericFiberDVRFracIsoE V E 𝒜).hom =
      (Limits.pullback.fst (Limits.pullback.snd A_K.hom (Spec.algebraMap (DVRFrac V E) K₁))
        (Spec.algebraMap E₁ F₁ ≫ Spec.algebraMap K₁ E₁) ≫
        Limits.pullback.fst A_K.hom (Spec.algebraMap (DVRFrac V E) K₁)) ≫ (genericFiberDVRFracIsoE V E 𝒜).hom := by
    rw [← Category.assoc, Over.pullbackCompIsoOfEq_hom_app_left_fst (a := Spec.algebraMap E₁ F₁ ≫ Spec.algebraMap K₁ E₁)
      (b := Spec.algebraMap (DVRFrac V E) K₁) (d := d₁) rfl A_K]
  rw [Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h34)).trans ?_
  refine (Eq.trans (Category.assoc _ _ _) (congrArg (_ ≫ ·) h2a)).trans ?_
  rw [← Category.assoc, ← Category.assoc]; erw [h3]; simp only [Category.assoc]; rfl

end TowerIso
end Lib.AlgebraicGeometry.Degeneration
