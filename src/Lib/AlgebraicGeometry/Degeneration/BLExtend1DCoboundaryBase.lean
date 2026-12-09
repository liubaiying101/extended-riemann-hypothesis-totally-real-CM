module

public import Lib.AlgebraicGeometry.Degeneration.BoxGridGlue
public import Lib.AlgebraicGeometry.Degeneration.BoxProjectiveTrivialize
public import Lib.AlgebraicGeometry.Degeneration.GroupChartFormalLog
public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeCompact
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusOps
import Lib.AlgebraicGeometry.Degeneration.BLExtendApprox
import Lib.AlgebraicGeometry.Degeneration.FormalGroupChartBase
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # BL84 Coboundary Extension Base Helpers (`BLExtend1DCoboundaryBase`) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

section BasicHelpers
variable {K R₁ R₂ R₃ : Type} [Field K] [CommRing R₁] [Algebra K R₁] [CommRing R₂] [Algebra K R₂] [CommRing R₃] [Algebra K R₃]
  {A : Over (Spec (CommRingCat.of K))} [GrpObj A]

/-- Morphism `Over.mk (Spec.algebraMap K R₂) ⟶ Over.mk (Spec.algebraMap K R₁)` induced by `φ : R₁ →ₐ[K] R₂`. -/
def specOver (φ : R₁ →ₐ[K] R₂) : Over.mk (Spec.algebraMap K R₂) ⟶ Over.mk (Spec.algebraMap K R₁) :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; exact φ.commutes x

theorem specOver_comp (ψ : R₂ →ₐ[K] R₃) (φ : R₁ →ₐ[K] R₂) : specOver ψ ≫ specOver φ = specOver (ψ.comp φ) := by
  ext1; change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
theorem specOver_comp_one (φ : R₁ →ₐ[K] R₂) : specOver φ ≫ (1 : Over.mk (Spec.algebraMap K R₁) ⟶ A) = 1 := by
  rw [Hom.one_def, Hom.one_def, ← Category.assoc]; congr 1; exact Subsingleton.elim _ _
theorem specOver_comp_mul (φ : R₁ →ₐ[K] R₂) (u v : Over.mk (Spec.algebraMap K R₁) ⟶ A) : specOver φ ≫ (u * v) = (specOver φ ≫ u) * (specOver φ ≫ v) := by
  rw [Hom.mul_def, Hom.mul_def, ← Category.assoc]; congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
theorem specOver_comp_inv (φ : R₁ →ₐ[K] R₂) (u : Over.mk (Spec.algebraMap K R₁) ⟶ A) : specOver φ ≫ u⁻¹ = (specOver φ ≫ u)⁻¹ := by
  rw [Hom.inv_def, Hom.inv_def, Category.assoc]
theorem specOver_comp_prod [IsCommMonObj A] {I : Type*} [DecidableEq I] (s : Finset I) (φ : R₁ →ₐ[K] R₂) (u : I → (Over.mk (Spec.algebraMap K R₁) ⟶ A)) :
    specOver φ ≫ ∏ i ∈ s, u i = ∏ i ∈ s, (specOver φ ≫ u i) := by
  induction s using Finset.induction_on with | empty => rw [Finset.prod_empty, Finset.prod_empty, specOver_comp_one] | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, specOver_comp_mul, ih]
theorem specOver_comp_pointOfAlgHom {g : ℕ} {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) (φ : R₁ →ₐ[K] R₂) :
    letI := A.hom.sectionsAlgebra G.W₀; ∀ p : Γ(A.left, G.W₀) →ₐ[K] R₁, specOver φ ≫ G.pointOfAlgHom p = G.pointOfAlgHom (φ.comp p) := by
  let := A.hom.sectionsAlgebra G.W₀; intro p; ext1; change Spec.map _ ≫ Spec.map _ ≫ G.W₀_affine.fromSpec = _; rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; rfl
end BasicHelpers

theorem specOver_comp_expPt {K B₁ B₂ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂]
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} {G : GroupChartAtOne g A W_init}
    (D : AnalyticGroupLogData K g A G) (φ : B₁ →ₐ[K] B₂) (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) (x : {t : Fin g → B₁ // ∀ i, ‖t i‖ ≤ D.ε}) :
    specOver φ ≫ D.expPt x = D.expPt ⟨fun i ↦ φ (x.1 i), fun i ↦ (hφ _).trans (x.2 i)⟩ := Over.OverMorphism.ext (D.expPt_comp φ hφ x)

theorem expPt_mul' {K B : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} {G : GroupChartAtOne g A W_init}
    (D : AnalyticGroupLogData K g A G) (x y : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}) :
    D.expPt x * D.expPt y = D.expPt ⟨x.1 + y.1, fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩ := D.expPt_mul x y

def symRadii (g : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : PolyannulusRadii g where
  ρ _ := q; R _ := q⁻¹; pos _ := hq0; le _ := hq1.le.trans ((one_le_inv₀ hq0).mpr hq1.le)
theorem unit_le_symRadii (g : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : PolyannulusRadii.unit g ≤ symRadii g hq0 hq1 := fun _ ↦ ⟨hq1.le, (one_le_inv₀ hq0).mpr hq1.le⟩
theorem symRadii_le (g : ℕ) {q₁ q₂ : ℝ} (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1) (h : q₁ ≤ q₂) :
    symRadii g hq₂0 hq₂1 ≤ symRadii g hq₁0 hq₁1 := fun _ ↦ ⟨h, inv_anti₀ hq₁0 h⟩

theorem PolyannulusRadii.append_le_append {g₁ g₂ : ℕ} {r₁ r₁' : PolyannulusRadii g₁} {r₂ r₂' : PolyannulusRadii g₂}
    (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') : r₁.append r₂ ≤ r₁'.append r₂' :=
  Fin.addCases (fun i ↦ by simpa only [append_ρ_castAdd, append_R_castAdd] using h₁ i) (fun j ↦ by simpa only [append_ρ_natAdd, append_R_natAdd] using h₂ j)
theorem PolyannulusRadii.mul_le_mul {g : ℕ} {r₁ r₁' r₂ r₂' : PolyannulusRadii g} (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') : r₁.mul r₂ ≤ r₁'.mul r₂' := fun i ↦
  ⟨_root_.mul_le_mul (h₁ i).1 (h₂ i).1 (r₂'.pos i).le (r₁.pos i).le, _root_.mul_le_mul (h₁ i).2 (h₂ i).2 ((r₂.pos i).le.trans (r₂.le i)) ((r₁'.pos i).le.trans (r₁'.le i))⟩

def appendEquiv {g₁ g₂ : ℕ} : (Fin g₁ → ℤ) × (Fin g₂ → ℤ) ≃+ (Fin (g₁ + g₂) → ℤ) where
  toFun p := Fin.append p.1 p.2
  invFun k := (fun i ↦ k (Fin.castAdd g₂ i), fun j ↦ k (Fin.natAdd g₁ j))
  left_inv _ := Prod.ext (funext fun i ↦ Fin.append_left _ _ i) (funext fun j ↦ Fin.append_right _ _ j)
  right_inv k := funext fun j ↦ by
    obtain hj | hj := lt_or_ge (j : ℕ) g₁
    · rw [show j = Fin.castAdd g₂ ⟨j, hj⟩ from Fin.ext rfl]; exact Fin.append_left _ _ _
    · rw [show j = Fin.natAdd g₁ ⟨j - g₁, by omega⟩ from Fin.ext (by simp; omega)]; exact Fin.append_right _ _ _
  map_add' _ _ := funext fun j ↦ by
    obtain hj | hj := lt_or_ge (j : ℕ) g₁
    · rw [show j = Fin.castAdd g₂ ⟨j, hj⟩ from Fin.ext rfl]; simp only [Pi.add_apply, Fin.append_left]; rfl
    · rw [show j = Fin.natAdd g₁ ⟨j - g₁, by omega⟩ from Fin.ext (by simp; omega)]; simp only [Pi.add_apply, Fin.append_right]; rfl

theorem append_eq_append_iff {g₁ g₂ : ℕ} {m₁ m₂ : Fin g₁ → ℤ} {n₁ n₂ : Fin g₂ → ℤ} :
    Fin.append m₁ n₁ = Fin.append m₂ n₂ ↔ m₁ = m₂ ∧ n₁ = n₂ := ⟨fun h ↦ Prod.mk.inj (appendEquiv.injective h), fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
theorem eq_append {g₁ g₂ : ℕ} (k : Fin (g₁ + g₂) → ℤ) : ∃ m n, k = Fin.append m n := ⟨_, _, (appendEquiv.apply_symm_apply k).symm⟩

theorem eq_of_bounded_linear_monomial' {K A : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAddCommGroup A] [NormedSpace K A] [IsUltrametricDist A] {g : ℕ} {r : PolyannulusRadii g}
    (L₁ L₂ : Polyannulus K g r →ₗ[K] A) (hL₁ : ∀ f, ‖L₁ f‖ ≤ ‖f‖) (hL₂ : ∀ f, ‖L₂ f‖ ≤ ‖f‖)
    (hmon : ∀ m c, L₁ (Polyannulus.monomial r m c) = L₂ (Polyannulus.monomial r m c)) (f : Polyannulus K g r) : L₁ f = L₂ f := by
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
  obtain ⟨S, hS⟩ := exists_finset_norm_sub_laurentTrunc_lt f hε
  rw [show L₁ f - L₂ f = L₁ (f - laurentTrunc S f r) - L₂ (f - laurentTrunc S f r) by simp [laurentTrunc, map_sub, map_sum, hmon], zero_add, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hL₁ _).trans hS.le) ((norm_neg _).trans_le ((hL₂ _).trans hS.le)))

theorem norm_finset_sum_lt {E I : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset I) (f : I → E) {c : ℝ} (hc : 0 < c) (hf : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a t ha ih => rw [Finset.sum_insert ha]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

section MulPullback
namespace Polyannulus
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

open Classical in
/-- Contractive `K`-algebra hom sending `monomial r₁ m c ↦ monomial r₂ (σ m) c` for an injective additive exponent map `σ`. -/
def mapExp {d₁ d₂ : ℕ} {r₁ : PolyannulusRadii d₁} {r₂ : PolyannulusRadii d₂}
    (σ : (Fin d₁ → ℤ) →+ (Fin d₂ → ℤ)) (hσ_inj : Function.Injective σ)
    (hσ_w : ∀ m, polyannulusWeight r₂.ρ r₂.R (σ m) ≤ polyannulusWeight r₁.ρ r₁.R m) :
    Polyannulus K d₁ r₁ →ₐ[K] Polyannulus K d₂ r₂ :=
  let toF (f : Polyannulus K d₁ r₁) : Polyannulus K d₂ r₂ :=
    ⟨fun k ↦ if h : ∃ m, σ m = k then f.coeff h.choose else 0,
     Metric.tendsto_nhds.mpr fun ε hε ↦ by
      have hfin := f.finite_norm_coeff_mul_weight_ge hε
      filter_upwards [(hfin.toFinset.image σ).finite_toSet.compl_mem_cofinite] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r₂.pos r₂.le k).le)]
      split_ifs with h
      · have hw : polyannulusWeight r₂.ρ r₂.R k ≤ polyannulusWeight r₁.ρ r₁.R h.choose := by simpa only [h.choose_spec] using hσ_w h.choose
        exact lt_of_not_ge fun hge ↦ hk (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨h.choose, hfin.mem_toFinset.mpr (hge.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))), h.choose_spec⟩))
      · simp [hε]⟩
  have hmon (m : Fin d₁ → ℤ) (c : K) : toF (monomial r₁ m c) = monomial r₂ (σ m) c := ext fun k ↦ by
    change (if h : ∃ m', σ m' = k then (monomial r₁ m c).coeff h.choose else 0) = (monomial r₂ (σ m) c).coeff k
    rw [monomial_coeff]; by_cases h1 : ∃ m', σ m' = k
    · rw [dite_eq_left h1, monomial_coeff]; by_cases h2 : k = σ m
      · rw [ite_eq_left h2, ite_eq_left (hσ_inj (h1.choose_spec.trans h2))]
      · rw [ite_eq_right h2, ite_eq_right fun heq ↦ h2 (by rw [← heq, h1.choose_spec])]
    · rw [dite_eq_right h1, ite_eq_right fun h2 ↦ h1 ⟨m, h2.symm⟩]
  boundedAlgHom toF
    (fun f h ↦ ext fun k ↦ by change (if h' : ∃ m, σ m = k then (f + h).coeff h'.choose else 0) = (if h' : ∃ m, σ m = k then f.coeff h'.choose else 0) + (if h' : ∃ m, σ m = k then h.coeff h'.choose else 0); split_ifs <;> simp [add_coeff])
    (fun c f ↦ ext fun k ↦ by change (if h' : ∃ m, σ m = k then (c • f).coeff h'.choose else 0) = c * (if h' : ∃ m, σ m = k then f.coeff h'.choose else 0); split_ifs <;> simp [smul_coeff])
    (fun f ↦ norm_le_iff.mpr fun k ↦ by
      change ‖if h : ∃ m, σ m = k then f.coeff h.choose else 0‖ * polyannulusWeight r₂.ρ r₂.R k ≤ ‖f‖
      split_ifs with h
      · have hw : polyannulusWeight r₂.ρ r₂.R k ≤ polyannulusWeight r₁.ρ r₁.R h.choose := by simpa only [h.choose_spec] using hσ_w h.choose
        exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (norm_coeff_mul_weight_le f _)
      · simp [norm_nonneg])
    (by rw [← monomial_zero_one, hmon, map_zero, monomial_zero_one])
    (fun m₁ m₂ c₁ c₂ ↦ by rw [monomial_mul, hmon, hmon, hmon, monomial_mul, map_add])

theorem mapExp_coeff_apply {d₁ d₂ : ℕ} {r₁ : PolyannulusRadii d₁} {r₂ : PolyannulusRadii d₂}
    (σ : (Fin d₁ → ℤ) →+ (Fin d₂ → ℤ)) (hσ_inj : Function.Injective σ) (hσ_w : ∀ m, polyannulusWeight r₂.ρ r₂.R (σ m) ≤ polyannulusWeight r₁.ρ r₁.R m) (f : Polyannulus K d₁ r₁) (m : Fin d₁ → ℤ) :
    (mapExp σ hσ_inj hσ_w f).coeff (σ m) = f.coeff m := by
  classical
  let h : ∃ m', σ m' = σ m := ⟨m, rfl⟩
  change (if h' : ∃ m', σ m' = σ m then f.coeff h'.choose else 0) = f.coeff m
  rw [dite_eq_left h, hσ_inj h.choose_spec]

theorem mapExp_coeff_of_notMem {d₁ d₂ : ℕ} {r₁ : PolyannulusRadii d₁} {r₂ : PolyannulusRadii d₂}
    (σ : (Fin d₁ → ℤ) →+ (Fin d₂ → ℤ)) (hσ_inj : Function.Injective σ) (hσ_w : ∀ m, polyannulusWeight r₂.ρ r₂.R (σ m) ≤ polyannulusWeight r₁.ρ r₁.R m) (f : Polyannulus K d₁ r₁) {k : Fin d₂ → ℤ} (hk : ∀ m, σ m ≠ k) :
    (mapExp σ hσ_inj hσ_w f).coeff k = 0 := by
  classical
  change (if h : ∃ m, σ m = k then f.coeff h.choose else 0) = 0; rw [dite_eq_right fun ⟨m, hm⟩ ↦ hk m hm]

@[simp] theorem mapExp_monomial {d₁ d₂ : ℕ} {r₁ : PolyannulusRadii d₁} {r₂ : PolyannulusRadii d₂}
    (σ : (Fin d₁ → ℤ) →+ (Fin d₂ → ℤ)) (hσ_inj : Function.Injective σ) (hσ_w : ∀ m, polyannulusWeight r₂.ρ r₂.R (σ m) ≤ polyannulusWeight r₁.ρ r₁.R m) (m : Fin d₁ → ℤ) (c : K) :
    mapExp σ hσ_inj hσ_w (monomial r₁ m c) = monomial r₂ (σ m) c := ext fun k ↦ by
  by_cases h : ∃ m', σ m' = k
  · obtain ⟨m', rfl⟩ := h; rw [mapExp_coeff_apply, monomial_coeff, monomial_coeff]; simp only [hσ_inj.eq_iff]
  · push Not at h; rw [mapExp_coeff_of_notMem _ _ _ _ h, monomial_coeff, ite_eq_right (Ne.symm (h m))]

theorem norm_mapExp_le {d₁ d₂ : ℕ} {r₁ : PolyannulusRadii d₁} {r₂ : PolyannulusRadii d₂}
    (σ : (Fin d₁ → ℤ) →+ (Fin d₂ → ℤ)) (hσ_inj : Function.Injective σ) (hσ_w : ∀ m, polyannulusWeight r₂.ρ r₂.R (σ m) ≤ polyannulusWeight r₁.ρ r₁.R m) (f : Polyannulus K d₁ r₁) :
    ‖mapExp σ hσ_inj hσ_w f‖ ≤ ‖f‖ := norm_le_iff.mpr fun k ↦ by
  by_cases h : ∃ m, σ m = k
  · obtain ⟨m, rfl⟩ := h; rw [mapExp_coeff_apply]; exact (mul_le_mul_of_nonneg_left (hσ_w m) (norm_nonneg _)).trans (norm_coeff_mul_weight_le f m)
  · push Not at h; rw [mapExp_coeff_of_notMem _ _ _ _ h, norm_zero, zero_mul]; exact norm_nonneg f

def dupExpHom (g : ℕ) : (Fin g → ℤ) →+ (Fin (g + g) → ℤ) := appendEquiv.toAddMonoidHom.comp (AddMonoidHom.prod (.id _) (.id _))

/-- Multiplicative pullback `f(z) ↦ f(x * y)` from `Polyannulus K g (r.mul r)` to `Polyannulus K (g + g) (r.append r)`. -/
def mulPullback {g : ℕ} (r : PolyannulusRadii g) : Polyannulus K g (r.mul r) →ₐ[K] Polyannulus K (g + g) (r.append r) :=
  mapExp (dupExpHom g) (fun _ _ h ↦ (append_eq_append_iff.mp h).1)
    fun m ↦ by change polyannulusWeight (r.append r).ρ (r.append r).R (Fin.append m m) ≤ _; rw [polyannulusWeight_append, polyannulusWeight_mul_self]

@[simp] theorem mulPullback_coeff {g : ℕ} (r : PolyannulusRadii g) (f : Polyannulus K g (r.mul r)) (m n : Fin g → ℤ) :
    (mulPullback r f).coeff (Fin.append m n) = if m = n then f.coeff m else 0 := by
  split_ifs with h
  · subst h; exact mapExp_coeff_apply (dupExpHom g) _ _ f m
  · exact mapExp_coeff_of_notMem (dupExpHom g) _ _ f fun p hp ↦ h (by obtain ⟨h1, h2⟩ := append_eq_append_iff.mp hp; exact h1.symm.trans h2)
@[simp] theorem mulPullback_monomial {g : ℕ} (r : PolyannulusRadii g) (m : Fin g → ℤ) (c : K) :
    mulPullback r (monomial (r.mul r) m c) = monomial (r.append r) (Fin.append m m) c := mapExp_monomial _ _ _ m c
theorem norm_mulPullback_le {g : ℕ} (r : PolyannulusRadii g) (f : Polyannulus K g (r.mul r)) : ‖mulPullback r f‖ ≤ ‖f‖ := norm_mapExp_le _ _ _ f
theorem mulPullback_restrict {g : ℕ} {r₁ r₂ : PolyannulusRadii g} (h : r₁ ≤ r₂) (f : Polyannulus K g (r₂.mul r₂)) :
    restrict (PolyannulusRadii.append_le_append h h) (mulPullback r₂ f) = mulPullback r₁ (restrict (PolyannulusRadii.mul_le_mul h h) f) := rfl

theorem eval_mulPullback {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L] {g : ℕ}
    (r : PolyannulusRadii g) (x y : Fin g → Lˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r.R i) (hy : ∀ i, r.ρ i ≤ ‖(y i).val‖ ∧ ‖(y i).val‖ ≤ r.R i) (f : Polyannulus K g (r.mul r)) :
    let hxy : ∀ j, (r.append r).ρ j ≤ ‖(Fin.append x y j).val‖ ∧ ‖(Fin.append x y j).val‖ ≤ (r.append r).R j :=
      Fin.addCases (fun i ↦ by simp only [PolyannulusRadii.append_ρ_castAdd, PolyannulusRadii.append_R_castAdd, Fin.append_left]; exact hx i)
        (fun j ↦ by simp only [PolyannulusRadii.append_ρ_natAdd, PolyannulusRadii.append_R_natAdd, Fin.append_right]; exact hy j)
    let hmul : ∀ i, (r.mul r).ρ i ≤ ‖((x * y) i).val‖ ∧ ‖((x * y) i).val‖ ≤ (r.mul r).R i := fun i ↦ by
      simpa [PolyannulusRadii.mul, Units.val_mul, norm_mul] using ⟨mul_le_mul (hx i).1 (hy i).1 (r.pos i).le (norm_nonneg _), mul_le_mul (hx i).2 (hy i).2 (norm_nonneg _) ((r.pos i).le.trans (r.le i))⟩
    eval (r.append r) (Fin.append x y) hxy (mulPullback r f) = eval (r.mul r) (x * y) hmul f := by
  intro hxy hmul
  refine eq_of_bounded_linear_monomial' ((eval (r.append r) (Fin.append x y) hxy).comp (mulPullback r)).toLinearMap (eval (r.mul r) (x * y) hmul).toLinearMap
    (fun h ↦ (norm_eval_le _ _ hxy _).trans (norm_mulPullback_le r h)) (fun h ↦ norm_eval_le _ _ hmul h) (fun m c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, mulPullback_monomial, eval_monomial]; congr 1
  simp only [evalChar, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

theorem inl_coeff {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (f : Polyannulus K g₁ r₁) (m : Fin g₁ → ℤ) (n : Fin g₂ → ℤ) :
    (inl r₁ r₂ f).coeff (Fin.append m n) = if n = 0 then f.coeff m else 0 := by
  change (f.append (1 : Polyannulus K g₂ r₂)).coeff (Fin.append m n) = _; rw [append_coeff, ← monomial_zero_one (r := r₂), monomial_coeff]; split_ifs <;> simp
theorem inr_coeff {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (f : Polyannulus K g₂ r₂) (m : Fin g₁ → ℤ) (n : Fin g₂ → ℤ) :
    (inr r₁ r₂ f).coeff (Fin.append m n) = if m = 0 then f.coeff n else 0 := by
  change ((1 : Polyannulus K g₁ r₁).append f).coeff (Fin.append m n) = _; rw [append_coeff, ← monomial_zero_one (r := r₁), monomial_coeff]; split_ifs <;> simp
@[simp] theorem inl_monomial {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (m : Fin g₁ → ℤ) (c : K) :
    inl r₁ r₂ (monomial r₁ m c) = monomial (r₁.append r₂) (Fin.append m 0) c := ext fun k ↦ by
  obtain ⟨a, b, rfl⟩ := eq_append k; rw [inl_coeff, monomial_coeff, monomial_coeff]; by_cases hb : b = 0 <;> simp [hb, append_eq_append_iff]
@[simp] theorem inr_monomial {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (n : Fin g₂ → ℤ) (c : K) :
    inr r₁ r₂ (monomial r₂ n c) = monomial (r₁.append r₂) (Fin.append 0 n) c := ext fun k ↦ by
  obtain ⟨a, b, rfl⟩ := eq_append k; rw [inr_coeff, monomial_coeff, monomial_coeff]; by_cases ha : a = 0 <;> simp [ha, append_eq_append_iff]
theorem norm_inl_le {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (f : Polyannulus K g₁ r₁) : ‖inl r₁ r₂ f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr fun k ↦ by obtain ⟨m, n, rfl⟩ := eq_append k; rw [inl_coeff, polyannulusWeight_append]; split_ifs with h <;> simp [h, norm_coeff_mul_weight_le]
theorem norm_inr_le {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (f : Polyannulus K g₂ r₂) : ‖inr r₁ r₂ f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr fun k ↦ by obtain ⟨m, n, rfl⟩ := eq_append k; rw [inr_coeff, polyannulusWeight_append]; split_ifs with h <;> simp [h, norm_coeff_mul_weight_le]
end Polyannulus
end MulPullback

section CoboundaryShrink
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} {G : GroupChartAtOne g A W_init}

private lemma expAlg_norm_le_of_eps_eq_zero (D : AnalyticGroupLogData K g A G) (q : Γ(A.left, G.W₀)) (hq : letI := A.hom.sectionsAlgebra G.W₀; G.eps q = 0) :
    ∃ C ≥ 0, ∀ {r_e : ℝ}, 0 < r_e → r_e ≤ D.ε → ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
      (h : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖h.1 i‖ ≤ r_e) → ‖D.expAlg h q‖ ≤ C * (r_e / D.ε) := by
  let := A.hom.sectionsAlgebra G.W₀; have : Fact (0 < D.ε) := ⟨D.hε⟩; have : ∀ i : Fin g, Fact (0 < (fun _ : Fin g ↦ D.ε) i) := fun _ ↦ ⟨D.hε⟩
  let Tε := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin g ↦ D.ε)
  let resXε : {t : Fin g → Tε // ∀ i, ‖t i‖ ≤ D.ε} := ⟨fun i ↦ ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ _⟩, fun i ↦ (MvPowerSeries.norm_X i).le⟩
  have hcc0 : MvPowerSeries.constantCoeff ((D.expAlg resXε q : Tε) : MvPowerSeries (Fin g) K) = 0 := by
    let ev0 : Tε →ₐ[K] K := { MvPowerSeries.restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using D.hε.le) with commutes' := fun a ↦ by dsimp only [Tε]; simp }
    have hcomp := D.expAlg_comp ev0 (fun b ↦ MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ b) resXε
    have harg0 : (⟨fun i ↦ ev0 (resXε.1 i), fun i ↦ (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _).trans (resXε.2 i)⟩ : {t : Fin g → K // ∀ i, ‖t i‖ ≤ D.ε}) = ⟨0, fun _ ↦ by simpa using D.hε.le⟩ :=
      Subtype.ext <| funext fun i ↦ by change MvPowerSeries.restrictedEval₂ _ _ _ _ ⟨MvPowerSeries.X i, _⟩ = 0; rw [MvPowerSeries.restrictedEval₂_X]; rfl
    rw [harg0, D.expAlg_zero] at hcomp; have h0 : ev0 (D.expAlg resXε q) = 0 := by have := AlgHom.congr_fun hcomp q; simpa [hq] using this
    have hterm0 : TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) (D.expAlg resXε q) 0 = MvPowerSeries.constantCoeff ((D.expAlg resXε q : Tε) : MvPowerSeries (Fin g) K) := by rw [TauCeti.Huber.weightedEvalTerm_def]; simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hsingle := hterm0 ▸ hasSum_single (f := TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) (D.expAlg resXε q)) 0 fun t ht ↦ by obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ht; rw [TauCeti.Huber.weightedEvalTerm_def, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
    exact ((MvPowerSeries.hasSum_restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using D.hε.le) (D.expAlg resXε q)).unique hsingle).symm.trans h0
  refine ⟨‖D.expAlg resXε q‖, norm_nonneg _, fun {r_e} hr0 hr_le {B} _ _ _ _ _ h hh ↦ ?_⟩
  have : Fact (0 < r_e) := ⟨hr0⟩; have : ∀ i : Fin g, Fact (0 < (fun _ : Fin g ↦ r_e) i) := fun _ ↦ ⟨hr0⟩
  let evh : Tε →ₐ[K] B := { MvPowerSeries.restrictedEval₂ (algebraMap K B) h.1 (fun c ↦ by simp) h.2 with commutes' := fun c ↦ by dsimp only [Tε]; simp }
  have hcomp := D.expAlg_comp evh (fun b ↦ MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ b) resXε
  have harg : (⟨fun i ↦ evh (resXε.1 i), fun i ↦ (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _).trans (resXε.2 i)⟩ : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}) = h := Subtype.ext <| funext fun i ↦ by change MvPowerSeries.restrictedEval₂ _ _ _ _ ⟨MvPowerSeries.X i, _⟩ = _; rw [MvPowerSeries.restrictedEval₂_X]
  rw [harg] at hcomp; have heq : D.expAlg h q = MvPowerSeries.restrictedEval₂ (algebraMap K B) h.1 (fun c ↦ by simp) hh ⟨(D.expAlg resXε q : MvPowerSeries (Fin g) K), isRestricted_of_le hr0.le hr_le (D.expAlg resXε q).property⟩ := by
    rw [← AlgHom.congr_fun hcomp q]; dsimp only [AlgHom.comp_apply, evh, Tε]; simp only [AlgHom.coe_mk, MvPowerSeries.restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]
  rw [heq, mul_comm]; exact (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _).trans (norm_rescaled_le_of_constantCoeff_zero hr_le (D.expAlg resXε q) hcc0)

/-- Small `‖t‖ ≤ r_cob` forces `D.expAlg t` strictly inside `D.ε` and `D.δ_rad` on all `D.C` chart generators. -/
theorem exists_delta_coboundary_shrink (D : AnalyticGroupLogData K g A G) :
    ∃ r_cob ∈ Set.Ioo (0 : ℝ) D.ε, ∀ (B : Type) [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
      (t : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖t.1 i‖ ≤ r_cob) →
        (letI := A.hom.sectionsAlgebra G.W₀; ∀ j : Fin g, ‖D.expAlg t (D.C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inl j))))‖ < D.ε) ∧
        (letI := A.hom.sectionsAlgebra G.W₀; ∀ k : Fin D.m, ‖D.expAlg t (D.C.evalHom (.X (.inr k))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inr k))))‖ < D.δ_rad) := by
  let := A.hom.sectionsAlgebra G.W₀
  choose Cx hCx_nn hCx using fun j : Fin g ↦ expAlg_norm_le_of_eps_eq_zero D (D.C.evalHom (.X (.inl j)) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inl j))))) (by simp)
  choose Cz hCz_nn hCz using fun k : Fin D.m ↦ expAlg_norm_le_of_eps_eq_zero D (D.C.evalHom (.X (.inr k)) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))) (by simp)
  let Cmax : ℝ := (∑ j : Fin g, Cx j) + ∑ k : Fin D.m, Cz k; have hSx : 0 ≤ ∑ j : Fin g, Cx j := Finset.sum_nonneg fun j _ ↦ hCx_nn j; have hSz : 0 ≤ ∑ k : Fin D.m, Cz k := Finset.sum_nonneg fun k _ ↦ hCz_nn k
  let t0 : ℝ := min (D.ε / 2) (D.δ_rad / 2); have ht0 : 0 < t0 := lt_min (half_pos D.hε) (half_pos D.hδ_rad)
  let r_cob : ℝ := min (D.ε / 2) (D.ε * t0 / (Cmax + 1)); have hr0 : 0 < r_cob := lt_min (half_pos D.hε) (div_pos (mul_pos D.hε ht0) (by linarith)); have hr_lt : r_cob < D.ε := (min_le_left _ _).trans_lt (half_lt_self D.hε)
  have hmul {C : ℝ} (hC0 : 0 ≤ C) (hCle : C ≤ Cmax) : C * (r_cob / D.ε) ≤ t0 :=
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ D.hε).mpr ((min_le_right _ _).trans_eq (by ring))) hC0).trans <| (mul_le_mul_of_nonneg_right hCle (by positivity)).trans <|
      (show Cmax * (t0 / (Cmax + 1)) = t0 * (Cmax / (Cmax + 1)) by ring) ▸ (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) ht0.le).trans_eq (mul_one t0)
  refine ⟨r_cob, ⟨hr0, hr_lt⟩, fun B _ _ _ _ _ t ht ↦ ⟨fun j ↦ ?_, fun k ↦ ?_⟩⟩
  · rw [show D.expAlg t (D.C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inl j)))) = D.expAlg t (D.C.evalHom (.X (.inl j)) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inl j))))) by rw [map_sub, (D.expAlg t).commutes]]
    exact (hCx j hr0 hr_lt.le t ht).trans_lt ((hmul (hCx_nn j) (by dsimp only [Cmax]; linarith [Finset.single_le_sum (fun l _ ↦ hCx_nn l) (Finset.mem_univ j)])).trans_lt ((min_le_left _ _).trans_lt (half_lt_self D.hε)))
  · rw [show D.expAlg t (D.C.evalHom (.X (.inr k))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inr k)))) = D.expAlg t (D.C.evalHom (.X (.inr k)) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))) by rw [map_sub, (D.expAlg t).commutes]]
    exact (hCz k hr0 hr_lt.le t ht).trans_lt ((hmul (hCz_nn k) (by dsimp only [Cmax]; linarith [Finset.single_le_sum (fun l _ ↦ hCz_nn l) (Finset.mem_univ k)])).trans_lt ((min_le_right _ _).trans_lt (half_lt_self D.hδ_rad)))
end CoboundaryShrink

section Extension1DBase
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- `u : T_r^d → A` satisfies the group-homomorphism identity on `r_h` (`r_h.mul r_h ≤ r`, `r_h ≤ r`). -/
def IsPolyannulusGroupHom {A : Over (Spec (CommRingCat.of K))} [GrpObj A] {d : ℕ} {r r_h : PolyannulusRadii d}
    (hmul : r_h.mul r_h ≤ r) (hle : r_h ≤ r) (u : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A) : Prop :=
  specOver ((Polyannulus.mulPullback r_h).comp (Polyannulus.restrict hmul)) ≫ u =
    (specOver ((Polyannulus.inl r_h r_h).comp (Polyannulus.restrict hle)) ≫ u) * (specOver ((Polyannulus.inr r_h r_h).comp (Polyannulus.restrict hle)) ≫ u)

/-- Two `Polyannulus K d (unit d)`-points of a projective `K`-scheme agreeing on the `unitSeq ϖ` grid are equal. -/
theorem overPt_eq_of_eval_unit_seq_eq {κ : Type} [Fintype κ] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {A : Over (Spec (CommRingCat.of K))} (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    {d : ℕ} (u v : Over.mk (Spec.algebraMap K (Polyannulus K d (PolyannulusRadii.unit d))) ⟶ A)
    (heq : ∀ n : Fin d → ℕ, specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit d) (fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n i)) (fun i ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n i)).le⟩)) ≫ u =
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit d) (fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n i)) (fun i ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n i)).le⟩)) ≫ v) : u = v := by
  let R := Polyannulus K d (PolyannulusRadii.unit d)
  obtain ⟨δu, hδu, hFu⟩ := exists_thin_projective_sections_of_spec_hom (le_refl (PolyannulusRadii.unit d)) u.left L hL.isLinearSystem
  obtain ⟨δv, hδv, hFv⟩ := exists_thin_projective_sections_of_spec_hom (le_refl (PolyannulusRadii.unit d)) v.left L hL.isLinearSystem
  obtain ⟨Fu, hFu_span, hFu_hc⟩ := hFu (PolyannulusRadii.unit d) le_rfl le_rfl (fun _ ↦ ⟨hδu.2.le, (one_le_inv₀ hδu.1).mpr hδu.2.le⟩)
  obtain ⟨Fv, hFv_span, hFv_hc⟩ := hFv (PolyannulusRadii.unit d) le_rfl le_rfl (fun _ ↦ ⟨hδv.2.le, (one_le_inv₀ hδv.1).mpr hδv.2.le⟩)
  have hres_id (f : Spec (.of R) ⟶ A.left) : Spec.map (CommRingCat.ofHom (Polyannulus.restrict (le_refl (PolyannulusRadii.unit d))).toRingHom) ≫ f = f := by
    rw [show (Polyannulus.restrict (le_refl (PolyannulusRadii.unit d))).toRingHom = RingHom.id R from rfl, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  have hcross (j₁ j₂ : κ) : Fu j₁ * Fv j₂ = Fu j₂ * Fv j₁ := sub_eq_zero.mp <| polyannulus_eq_zero_of_eval_unit_seq_zero ϖ hϖ0 hϖ1 _ fun n ↦ by
    let ev := Polyannulus.eval (K := K) (L := K) (PolyannulusRadii.unit d) (fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n i)) (fun i ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n i)).le⟩)
    have h1 := hFu_hc K ev.toRingHom; have h2 := hFv_hc K ev.toRingHom; rw [hres_id] at h1 h2
    rw [show Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ u.left = Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ v.left from congrArg Over.Hom.left (heq n)] at h1
    rw [map_sub, map_mul, map_mul, sub_eq_zero]; exact isHomogeneousCoords_cross_mul_eq h1 h2 j₁ j₂
  have hsum_one (F : κ → R) (hF : Ideal.span (Set.range F) = ⊤) : ∃ w : κ → R, ∑ j : κ, w j * F j = 1 := by
    classical
    obtain ⟨k, c, g, hsum⟩ := Submodule.mem_span_set'.mp (show (1 : R) ∈ Ideal.span (Set.range F) by rw [hF]; trivial)
    choose idx hidx using fun t : Fin k ↦ (g t).2; refine ⟨fun j ↦ ∑ t : Fin k, if j = idx t then c t else 0, ?_⟩
    calc ∑ j : κ, (∑ t : Fin k, if j = idx t then c t else 0) * F j = ∑ t : Fin k, ∑ j : κ, (if j = idx t then c t * F j else 0) := by simp only [Finset.sum_mul, ite_mul, zero_mul]; exact Finset.sum_comm
      _ = ∑ t : Fin k, c t * (g t).1 := Finset.sum_congr rfl fun t _ ↦ by simp [hidx t]
      _ = 1 := by simpa [smul_eq_mul] using hsum
  obtain ⟨wv, hwv⟩ := hsum_one Fv hFv_span; obtain ⟨wu, hwu⟩ := hsum_one Fu hFu_span; let lam : R := ∑ j : κ, wv j * Fu j; let mu : R := ∑ j : κ, wu j * Fv j
  have hlam (k : κ) : lam * Fv k = Fu k := by calc lam * Fv k = ∑ j : κ, wv j * (Fu k * Fv j) := by simp only [lam, Finset.sum_mul, mul_assoc, hcross _ k]
    _ = Fu k * ∑ j : κ, wv j * Fv j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = Fu k := by rw [hwv, mul_one]
  have hmu (k : κ) : mu * Fu k = Fv k := by calc mu * Fu k = ∑ j : κ, wu j * (Fv k * Fu j) := by simp only [mu, Finset.sum_mul, mul_assoc]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (Fv j), hcross k j, mul_comm (Fu j)]
    _ = Fv k * ∑ j : κ, wu j * Fu j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = Fv k := by rw [hwu, mul_one]
  have hlam_unit : IsUnit lam := IsUnit.of_mul_eq_one mu <| by calc lam * mu = (lam * mu) * ∑ k : κ, wv k * Fv k := by rw [hwv, mul_one]
    _ = ∑ k : κ, wv k * (mu * (lam * Fv k)) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 1 := by simp_rw [hlam, hmu, hwv]
  let V : κ → (Spec (CommRingCat.of R)).Opens := fun j ↦ PrimeSpectrum.basicOpen (Fu j)
  ext1; refine New.hom_ext_of_isOpenCover (V := V) (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hFu_span) fun j B t ht ↦ ?_
  obtain ⟨φ, hφ⟩ := (New.landsIn_opensRange (c := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (Fu j)))))).mp fun x _ ↦ by
    have hx : t x ∈ PrimeSpectrum.basicOpen (Fu j) := ht (TopologicalSpace.Opens.mem_top x); rwa [← Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) (Fu j)] at hx
  rw [← hφ, Category.assoc, Category.assoc]; congr 1
  let π := algebraMap R (Localization.Away (Fu j)); have hu1 := hFu_hc _ π; have hv1 := hFv_hc _ π; rw [hres_id] at hu1 hv1
  have hv1' : L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom π) ≫ v.left) (fun k ↦ π (Fu k)) := by
    rw [show (fun k ↦ π (Fu k)) = π lam • fun k ↦ π (Fv k) from funext fun k ↦ by simp [← hlam k]]; exact hv1.smul (hlam_unit.map π)
  exact hL.eq_of_isHomogeneousCoords (by rw [Category.assoc, Category.assoc, Over.w u, Over.w v]) hu1 hv1' ⟨j, (hu1.landsIn_iff_isUnit j).mpr (IsLocalization.Away.algebraMap_isUnit (Fu j))⟩

theorem exists_delta_forall_norm_restrict_lt {d : ℕ} {r₀ : PolyannulusRadii d} (hr₀ : PolyannulusRadii.unit d ≤ r₀) {I : Type*} [Fintype I]
    (F : I → Polyannulus K d r₀) {ε : ℝ} (hF : ∀ i, ‖Polyannulus.restrict hr₀ (F i)‖ < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (r : PolyannulusRadii d) (_hr_u : PolyannulusRadii.unit d ≤ r) (hr_le : r ≤ r₀),
      (∀ j, δ ≤ r.ρ j ∧ r.R j ≤ δ⁻¹) → ∀ i, ‖Polyannulus.restrict hr_le (F i)‖ < ε := by
  classical
  choose δi hδi hbd using fun i : I ↦ exists_delta_norm_restrict_lt hr₀ (F i) (hF i)
  let S : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image δi); let δ : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (Finset.le_max' S (1 / 2) (Finset.mem_insert_self _ _))
  have hδ1 : δ < 1 := (Finset.max'_lt_iff S _).mpr fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ by rw [h]; norm_num) fun hx' ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'; exact (hδi i).2
  refine ⟨δ, ⟨hδ0, hδ1⟩, fun r hr_u hr_le hr_δ i ↦ hbd i r hr_u hr_le fun j ↦ ?_⟩
  have hle : δi i ≤ δ := Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δi (Finset.mem_univ i)))
  exact ⟨hle.trans (hr_δ j).1, (hr_δ j).2.trans (inv_anti₀ (hδi i).1 hle)⟩
end Extension1DBase
end Lib.AlgebraicGeometry.Degeneration
