module

public import Lib.AlgebraicGeometry.Degeneration.EtaleHenselLift
public import Lib.AlgebraicGeometry.Degeneration.GroupChartFormalLog
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusOps
public import Lib.AlgebraicGeometry.Degeneration.ProjectiveMorphGlue
public import Lib.AlgebraicGeometry.Degeneration.StandardCoverRefine
public import Lib.AlgebraicGeometry.Degeneration.SwissCheeseCech
public import Lib.General.Geometry.ProjectiveSpace
import Lib.AlgebraicGeometry.Degeneration.FormalGroupChartBase
import Lib.AlgebraicGeometry.Degeneration.StandardCoverCech
import Lib.AlgebraicGeometry.Degeneration.SubmersiveHensel
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.RingTheory.Affinoid.QuotientNorm

/-! # Fixed-Disk Perturbed Projective Coordinates
Proves `exists_disk_perturbed_coords`: small perturbations `u₀ * D.expPt h` of `u₀ : Spec (SwissDisk K) ⟶ A`
with global projective coordinates `F₀` have close global homogeneous coordinates `F' : κ → SwissDisk K`. -/
@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct TauCeti MvPowerSeries TauCeti.MvPowerSeries
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory
namespace Lib.AlgebraicGeometry.Degeneration

private lemma normOneClass_residueNormedCommRing {K D : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CommRing D] [Algebra K D]
    (hD : IsAffinoidAlgebra K D) [Nontrivial D] : letI := hD.residueNormedCommRing; NormOneClass D := by
  let _ := hD.residueNormedCommRing; have _ := hD.residueAlgEquiv.symm.surjective.nontrivial
  exact ⟨by rw [← hD.norm_residueAlgEquiv, map_one]; exact Ideal.Quotient.normOneClass.norm_one⟩
private lemma norm_inv_one_sub_le {R : Type*} [NormedRing R] [NormOneClass R] [IsUltrametricDist R] {u : Rˣ} {w : R} (hu : (u : R) = 1 - w) (hw : ‖w‖ < 1) : ‖((u⁻¹ : Rˣ) : R)‖ ≤ 1 := by
  by_contra! hgt; have hm := congrArg (· * ((u⁻¹ : Rˣ) : R)) hu; simp only [sub_mul, one_mul, Units.mul_inv] at hm
  have hmul : ‖w * ((u⁻¹ : Rˣ) : R)‖ < ‖((u⁻¹ : Rˣ) : R)‖ := (norm_mul_le _ _).trans_lt ((mul_lt_mul_of_pos_right hw (zero_lt_one.trans hgt)).trans_eq (one_mul _))
  exact absurd ((congrArg norm (eq_add_of_sub_eq hm.symm)).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by simpa using hgt) hmul))) (lt_irrefl _)
private lemma map_restrictedEval₂_oneDim_cont {K B₁ B₂ : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂]
    (φ : B₁ →ₐ[K] B₂) (hcont : Continuous φ) (S : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ torusExpRadius K 1)) {z : B₁} (hz₁ : ‖z‖ ≤ torusExpRadius K 1) (hz₂ : ‖φ z‖ ≤ torusExpRadius K 1) :
    φ (restrictedEval₂ (algebraMap K B₁) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz₁) S) = restrictedEval₂ (algebraMap K B₂) (fun _ ↦ φ z) norm_algMap_le (fun _ ↦ hz₂) S := by
  rw [← (hasSum_restrictedEval₂ (algebraMap K B₁) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz₁) S).tsum_eq, ← (hasSum_restrictedEval₂ (algebraMap K B₂) (fun _ ↦ φ z) norm_algMap_le (fun _ ↦ hz₂) S).tsum_eq]
  change φ.toAddMonoidHom (∑' α, TauCeti.Huber.weightedEvalTerm (algebraMap K B₁) (fun _ ↦ z) S.1 α) = _
  rw [← ((S.property.summable_weightedEvalTerm (algebraMap K B₁) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz₁)).hasSum.map φ.toAddMonoidHom hcont).tsum_eq]
  exact tsum_congr fun α ↦ by simp [TauCeti.Huber.weightedEvalTerm_def, map_mul, map_pow, AlgHom.commutes]
private lemma exists_basicOpen_le_and_map_eq_one' {R T : Type} [CommRing R] [CommRing T] (π : R →+* T) (hπ : Function.Surjective π)
    (U : (Spec (.of R)).Opens) (hU : ∀ y : Spec (.of T), Spec.map (CommRingCat.ofHom π) y ∈ U) : ∃ f : R, PrimeSpectrum.basicOpen f ≤ U ∧ π f = 1 := by
  let J : Ideal R := Ideal.span {a : R | PrimeSpectrum.basicOpen a ≤ U}
  have htop : J ⊔ RingHom.ker π = ⊤ := by
    by_contra hne; obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
    have hcomap : (m.map π).comap π = m := by rw [Ideal.comap_map_of_surjective' π hπ, sup_eq_left.mpr (le_sup_right.trans hle)]
    have hmp : (m.map π).IsPrime := (Ideal.map_eq_top_or_isMaximal_of_surjective π hπ hm_max |>.resolve_left fun ht ↦ hm_max.ne_top (by rw [← hcomap, ht, Ideal.comap_top])).isPrime
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hma, haU⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open ((PrimeSpectrum.ext hcomap.symm : (⟨m, hm_max.isPrime⟩ : PrimeSpectrum R) = Spec.map (CommRingCat.ofHom π) ⟨m.map π, hmp⟩) ▸ hU _) U.isOpen
    exact hma ((le_sup_left.trans hle) (Ideal.subset_span haU))
  obtain ⟨f, hfJ, r, hrK, hfr⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ J ⊔ RingHom.ker π)
  exact ⟨f, fun 𝔭 h𝔭f ↦ by by_contra h𝔭U; exact h𝔭f ((Ideal.span_le.mpr fun a ha ↦ by by_contra ha'; exact h𝔭U (ha ha')) hfJ), by rw [← map_one π, ← hfr, map_add, RingHom.mem_ker.mp hrK, add_zero]⟩
private lemma eq_of_jointly_injective_spec_hom {K R I : Type} [Field K] [CommRing R] [Algebra K R] [Fintype I] [DecidableEq I]
    {A : Over (Spec (CommRingCat.of K))} [IsSeparated A.hom] {S : I → Type} [∀ i, CommRing (S i)] (π : ∀ i, R →+* S i)
    (hπ_inj : ∀ r : R, (∀ i, π i r = 0) → r = 0) {φ₁ φ₂ : Spec (CommRingCat.of R) ⟶ A.left} (h_over : φ₁ ≫ A.hom = φ₂ ≫ A.hom)
    (h_eq : ∀ i, Spec.map (CommRingCat.ofHom (π i)) ≫ φ₁ = Spec.map (CommRingCat.ofHom (π i)) ≫ φ₂) : φ₁ = φ₂ := by
  let ProdS := ∀ i : I, S i; let π_all : R →+* ProdS := RingHom.pi π
  have _ : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom π_all)) := (AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff _).mpr fun a b hab ↦ sub_eq_zero.mp (hπ_inj (a - b) fun i ↦ by rw [map_sub, sub_eq_zero]; exact congrFun hab i)
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom π_all)) A.hom h_over ?_
  let e_of : I → ProdS := fun i ↦ Pi.single i 1
  have hspan_e : Ideal.span (Set.range e_of) = ⊤ := (Ideal.eq_top_iff_one _).mpr <| by
    rw [show (1 : ProdS) = ∑ i : I, e_of i from funext fun j ↦ by change (1 : S j) = (∑ i : I, Pi.single i (1 : S i)) j; rw [Finset.sum_apply]; simp]; exact Ideal.sum_mem _ fun i _ ↦ Ideal.subset_span ⟨i, rfl⟩
  let V_e : I → (Spec (.of ProdS)).Opens := fun i ↦ PrimeSpectrum.basicOpen (e_of i); have hV_e : TopologicalSpace.IsOpenCover V_e := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hspan_e
  refine New.hom_ext_of_isOpenCover hV_e fun i B₀ t ht ↦ ?_; let ψ : ProdS →+* B₀ := (Spec.preimage t).hom
  have hu : IsUnit (ψ (e_of i)) := by
    by_contra hnu; obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hnu)
    have hmem : e_of i ∉ (t ⟨M, hM.isPrime⟩).asIdeal := ht (TopologicalSpace.Opens.mem_top (⟨M, hM.isPrime⟩ : PrimeSpectrum B₀))
    rw [← Spec.map_preimage t] at hmem; exact hmem (hle (Ideal.subset_span (Set.mem_singleton _)))
  have h1 : ψ (e_of i) = 1 := hu.mul_left_cancel (by rw [← map_mul, show e_of i * e_of i = e_of i from funext fun j ↦ if hj : j = i then by subst hj; change Pi.single j (1 : S j) j * Pi.single j 1 j = Pi.single j 1 j; simp else by change Pi.single i (1 : S i) j * Pi.single i 1 j = Pi.single i 1 j; simp [hj], mul_one])
  let ψ_i : S i →+* B₀ := RingHom.mk ⟨⟨fun x ↦ ψ (Pi.single i x), h1⟩, fun x y ↦ by dsimp only; rw [show Pi.single i (x * y) = Pi.single i x * Pi.single i y from funext fun j ↦ if hj : j = i then by subst hj; change Pi.single j (x * y) j = Pi.single j x j * Pi.single j y j; simp else by change Pi.single i (x * y) j = Pi.single i x j * Pi.single i y j; simp [hj], map_mul]⟩
    (by simp) (fun x y ↦ by dsimp only; rw [show Pi.single i (x + y) = Pi.single i x + Pi.single i y from funext fun j ↦ if hj : j = i then by subst hj; change Pi.single j (x + y) j = Pi.single j x j + Pi.single j y j; simp else by change Pi.single i (x + y) j = Pi.single i x j + Pi.single i y j; simp [hj], map_add])
  have ht_fac : t = Spec.map (CommRingCat.ofHom ψ_i) ≫ Spec.map (CommRingCat.ofHom (Pi.evalRingHom S i)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show ψ_i.comp (Pi.evalRingHom S i) = ψ from RingHom.ext fun a ↦ by
      change ψ (Pi.single i (a i)) = ψ a; rw [show Pi.single i (a i) = e_of i * a from funext fun j ↦ if hj : j = i then by subst hj; change Pi.single j (a j) j = Pi.single j (1 : S j) j * a j; simp else by change Pi.single i (a i) j = Pi.single i (1 : S i) j * a j; simp [hj], map_mul, h1, one_mul]]
    exact (Spec.map_preimage t).symm
  have hpi : Spec.map (CommRingCat.ofHom (Pi.evalRingHom S i)) ≫ Spec.map (CommRingCat.ofHom π_all) = Spec.map (CommRingCat.ofHom (π i)) := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  rw [ht_fac, Category.assoc, Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom (Pi.evalRingHom S i))), hpi, ← Category.assoc (Spec.map (CommRingCat.ofHom (Pi.evalRingHom S i))), hpi, h_eq i]
private lemma specMap_lift_pullbackSpecIso₂' {K B : Type} [Field K] [CommRing B] [Algebra K B] (A : Over (Spec (CommRingCat.of K)))
    {W₁ W₂ : A.left.Opens} (hW₁ : IsAffineOpen W₁) (hW₂ : IsAffineOpen W₂) (p : letI := A.hom.sectionsAlgebra W₁; Γ(A.left, W₁) →ₐ[K] B) (q : letI := A.hom.sectionsAlgebra W₂; Γ(A.left, W₂) →ₐ[K] B) :
    letI := A.hom.sectionsAlgebra W₁; letI := A.hom.sectionsAlgebra W₂
    let j₁ : Over.mk (Spec.algebraMap K Γ(A.left, W₁)) ⟶ A := Over.homMk hW₁.fromSpec (A.hom.fromSpec_toSpec hW₁); let j₂ : Over.mk (Spec.algebraMap K Γ(A.left, W₂)) ⟶ A := Over.homMk hW₂.fromSpec (A.hom.fromSpec_toSpec hW₂)
    let pt₁ : Over.mk (Spec.algebraMap K B) ⟶ A := Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ hW₁.fromSpec) (by rw [Category.assoc, A.hom.fromSpec_toSpec hW₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext p.commutes)
    let pt₂ : Over.mk (Spec.algebraMap K B) ⟶ A := Over.homMk (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ hW₂.fromSpec) (by rw [Category.assoc, A.hom.fromSpec_toSpec hW₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext q.commutes)
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift p q (fun _ _ ↦ Commute.all _ _)).toRingHom) ≫ (pullbackSpecIso K Γ(A.left, W₁) Γ(A.left, W₂)).inv ≫ (j₁ ⊗ₘ j₂).left = (CartesianMonoidalCategory.lift pt₁ pt₂).left := by
  let _ := A.hom.sectionsAlgebra W₁; let _ := A.hom.sectionsAlgebra W₂; intro j₁ j₂ pt₁ pt₂; rw [Over.lift_left]; apply Limits.pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Over.tensorHom_left_fst, Limits.pullback.lift_fst]; change _ ≫ (pullbackSpecIso K _ _).inv ≫ pullback.fst _ _ ≫ hW₁.fromSpec = _
    rw [pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; congr 3; exact RingHom.ext fun x ↦ (Algebra.TensorProduct.lift_tmul p q (fun _ _ ↦ Commute.all _ _) x 1).trans (by simp)
  · rw [Category.assoc, Category.assoc, Over.tensorHom_left_snd, Limits.pullback.lift_snd]; change _ ≫ (pullbackSpecIso K _ _).inv ≫ pullback.snd _ _ ≫ hW₂.fromSpec = _
    rw [pullbackSpecIso_inv_snd_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; congr 3; exact RingHom.ext fun x ↦ (Algebra.TensorProduct.lift_tmul p q (fun _ _ ↦ Commute.all _ _) 1 x).trans (by simp)

section Main
variable {K κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fintype κ]
  {g : ℕ} (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]

private theorem exists_fixed_chart_mul_stay (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) (D : AnalyticGroupLogData K g A G)
    (u₀ : Over.mk (Spec.algebraMap K (SwissDisk K)) ⟶ A) {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
    (φ : SwissDisk K →ₐ[K] B) (hφ_cont : Continuous φ) (k : κ) (hlands : New.LandsIn (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ u₀.left) (L.opens k))
    {ε_tr : ℝ} (hε_tr : 0 < ε_tr) :
    ∃ η_k ∈ Set.Ioo (0 : ℝ) D.ε, ∀ (h : {t : Fin g → SwissDisk K // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖h.1 i‖ ≤ η_k) →
      let u'_B := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (u₀ * D.expPt h).left
      New.LandsIn u'_B (L.opens k) ∧ ∀ l : κ, ‖L.transition k l (.of B) u'_B - L.transition k l (.of B) (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ u₀.left)‖ ≤ ε_tr := by
  classical
  let _ := A.hom.sectionsAlgebra (L.opens k); let _ := A.hom.sectionsAlgebra G.W₀
  obtain ⟨hUk, -, -, -, -⟩ := hL.exists_affine_chart k; let S_k := Γ(A.left, L.opens k); let R₀ := Γ(A.left, G.W₀)
  let u₀_B : Over.mk (Spec.algebraMap K B) ⟶ A := Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ u₀.left) (by rw [Category.assoc, Over.w u₀]; dsimp only [Over.mk_hom, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext φ.commutes)
  let ev_sec := New.PointFn.evalSection (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ u₀.left) hlands
  have hp₀_over : CommRingCat.ofHom (algebraMap K S_k) ≫ ev_sec = CommRingCat.ofHom (algebraMap K B) := Spec.map_injective <| by rw [Spec.map_comp, ← A.hom.fromSpec_toSpec hUk, ← Category.assoc]; dsimp only [ev_sec]; rw [New.PointFn.map_evalSection_fromSpec hUk hlands]; exact Over.w u₀_B
  let p₀ : S_k →ₐ[K] B := { ev_sec.hom with commutes' := fun c ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom hp₀_over) c }
  have hp₀_eq : Spec.map (CommRingCat.ofHom p₀.toRingHom) ≫ hUk.fromSpec = u₀_B.left := New.PointFn.map_evalSection_fromSpec hUk hlands
  let j_k : Over.mk (Spec.algebraMap K S_k) ⟶ A := Over.homMk hUk.fromSpec (A.hom.fromSpec_toSpec hUk); let j₀A : Over.mk (Spec.algebraMap K R₀) ⟶ A := Over.homMk G.W₀_affine.fromSpec (A.hom.fromSpec_toSpec G.W₀_affine)
  let μ_k : Spec (.of (S_k ⊗[K] R₀)) ⟶ A.left := (pullbackSpecIso K S_k R₀).inv ≫ (j_k ⊗ₘ j₀A).left ≫ μ[A].left
  let id_eps : S_k ⊗[K] R₀ →ₐ[K] S_k := Algebra.TensorProduct.lift (AlgHom.id K S_k) ((Algebra.ofId K S_k).comp G.eps) (fun _ _ ↦ Commute.all _ _)
  have hspec_id_eps : Spec.map (CommRingCat.ofHom id_eps.toRingHom) ≫ μ_k = hUk.fromSpec := by
    have h1 := congrArg (· ≫ μ[A].left) (specMap_lift_pullbackSpecIso₂' A hUk G.W₀_affine (AlgHom.id K S_k) ((Algebra.ofId K S_k).comp G.eps)); rw [← Category.assoc, ← Over.comp_left, ← Hom.mul_def] at h1
    let id_pt : Over.mk (Spec.algebraMap K S_k) ⟶ A := Over.homMk (Spec.map (CommRingCat.ofHom (AlgHom.id K S_k).toRingHom) ≫ hUk.fromSpec) (by rw [Category.assoc, A.hom.fromSpec_toSpec hUk, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl)
    have hmul1 : id_pt * G.pointOfAlgHom ((Algebra.ofId K S_k).comp G.eps) = j_k := by rw [G.pointOfAlgHom_comp_eps, mul_one]; ext1; simp [id_pt, j_k]
    exact (by simpa only [μ_k, id_eps, j_k, j₀A, id_pt, GroupChartAtOne.pointOfAlgHom, Category.assoc] using h1 : Spec.map (CommRingCat.ofHom id_eps.toRingHom) ≫ μ_k = (id_pt * G.pointOfAlgHom ((Algebra.ofId K S_k).comp G.eps)).left).trans (congrArg Over.Hom.left hmul1)
  obtain ⟨f, hfU, hf1_rh⟩ := exists_basicOpen_le_and_map_eq_one' id_eps.toRingHom (fun s ↦ ⟨s ⊗ₜ[K] 1, by simp [id_eps]⟩) (μ_k ⁻¹ᵁ L.opens k) fun y ↦ by change μ_k (Spec.map (CommRingCat.ofHom id_eps.toRingHom) y) ∈ L.opens k; rw [← Scheme.Hom.comp_apply, hspec_id_eps]; exact hUk.range_fromSpec.subset ⟨y, rfl⟩
  have hf1 : id_eps f = 1 := hf1_rh; let ι_f : Spec (.of (Localization.Away f)) ⟶ A.left := Spec.map (CommRingCat.ofHom (algebraMap (S_k ⊗[K] R₀) (Localization.Away f))) ≫ μ_k
  have hι_lands : New.LandsIn ι_f (L.opens k) := fun x _ ↦ hfU <| by
    have hx : Spec.map (CommRingCat.ofHom (algebraMap (S_k ⊗[K] R₀) (Localization.Away f))) x ∈ (Spec.map (CommRingCat.ofHom (algebraMap (S_k ⊗[K] R₀) (Localization.Away f)))).opensRange := ⟨x, rfl⟩
    rwa [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (S_k ⊗[K] R₀)) f] at hx
  let t_l (l : κ) : Localization.Away f := L.transition k l (.of (Localization.Away f)) ι_f; choose d_l hd_l using fun l : κ ↦ IsLocalization.surj (.powers f) (t_l l)
  let s_l (l : κ) : S_k := L.transition k l (.of S_k) hUk.fromSpec
  have h_id_eps_gl (l : κ) : id_eps (d_l l).1 = s_l l := by
    have hfu : IsUnit (id_eps.toRingHom f) := by change IsUnit (id_eps f); rw [hf1]; exact isUnit_one
    let id_loc : Localization.Away f →ₐ[K] S_k := IsLocalization.Away.liftAlgHom f hfu
    have hid_loc_comp : Spec.map (CommRingCat.ofHom id_loc.toRingHom) ≫ ι_f = hUk.fromSpec := by rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, show id_loc.toRingHom.comp (algebraMap _ _) = id_eps.toRingHom by rw [IsLocalization.Away.liftAlgHom_toRingHom]; exact IsLocalization.Away.lift_comp f hfu, hspec_id_eps]
    have hmul := congrArg id_loc (hd_l l); have hN : (d_l l).2.1 = f ^ (d_l l).2.2.choose := (d_l l).2.2.choose_spec.symm
    have h1 : id_loc (algebraMap (S_k ⊗[K] R₀) (Localization.Away f) (d_l l).1) = id_eps (d_l l).1 := IsLocalization.Away.lift_eq f hfu _
    have h2 : id_loc (algebraMap (S_k ⊗[K] R₀) (Localization.Away f) f) = 1 := (IsLocalization.Away.lift_eq f hfu f).trans hf1
    have h3 : id_loc (t_l l) = s_l l := by change CommRingCat.ofHom id_loc.toRingHom (L.transition k l (.of _) ι_f) = _; rw [← hL.isLinearSystem.isRegularOn_transition k l (CommRingCat.ofHom id_loc.toRingHom) ι_f hι_lands, hid_loc_comp]
    rw [map_mul, h3, h1, hN, map_pow, map_pow, h2, one_pow, mul_one] at hmul; exact hmul.symm
  have hker_decomp (z : S_k ⊗[K] R₀) : ∃ (n : ℕ) (a : Fin n → S_k) (q : Fin n → R₀), (∀ i, G.eps (q i) = 0) ∧ z - id_eps z ⊗ₜ[K] (1 : R₀) = ∑ i : Fin n, a i ⊗ₜ[K] q i :=
    TensorProduct.inductionOn (motive := fun z ↦ ∃ (n : ℕ) (a : Fin n → S_k) (q : Fin n → R₀), (∀ i, G.eps (q i) = 0) ∧ z - id_eps z ⊗ₜ[K] (1 : R₀) = ∑ i : Fin n, a i ⊗ₜ[K] q i) z
      (fun x y ↦ ⟨1, fun _ ↦ x, fun _ ↦ y - algebraMap K R₀ (G.eps y), fun _ ↦ by rw [map_sub, G.eps.commutes]; exact sub_self _, by
        simp only [id_eps, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, TensorProduct.tmul_sub]
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, TensorProduct.smul_tmul]⟩)
      (fun z₁ z₂ ⟨n₁, a₁, q₁, hq₁, he₁⟩ ⟨n₂, a₂, q₂, hq₂, he₂⟩ ↦ ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append q₁ q₂, Fin.addCases (fun i ↦ by simpa using hq₁ i) (fun i ↦ by simpa using hq₂ i), by
        rw [map_add, TensorProduct.add_tmul, show z₁ + z₂ - (id_eps z₁ ⊗ₜ[K] 1 + id_eps z₂ ⊗ₜ[K] 1) = (z₁ - id_eps z₁ ⊗ₜ[K] 1) + (z₂ - id_eps z₂ ⊗ₜ[K] 1) by abel, he₁, he₂, Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left, Fin.append_right]⟩)
  have _ : Fact (0 < D.ε) := ⟨D.hε⟩; let Tε := IsRestricted.subring (R := K) (fun _ : Fin g ↦ D.ε)
  let resXε : {t : Fin g → Tε // ∀ i, ‖t i‖ ≤ D.ε} := ⟨fun i ↦ ⟨X i, isRestricted_X _ _⟩, fun i ↦ (MvPowerSeries.norm_X i).le⟩; let φ_clm : SwissDisk K →L[K] B := { φ.toLinearMap with cont := hφ_cont }
  have hexp_ker_bound (q : R₀) (hq : G.eps q = 0) {η_k : ℝ} (hη0 : 0 < η_k) (hη_le : η_k ≤ D.ε) (h : {t : Fin g → SwissDisk K // ∀ i, ‖t i‖ ≤ D.ε}) (hh : ∀ i, ‖h.1 i‖ ≤ η_k) :
      ‖φ (D.expAlg h q)‖ ≤ ‖φ_clm‖ * ((η_k / D.ε) * ‖D.expAlg resXε q‖) := by
    have _ : Fact (0 < η_k) := ⟨hη0⟩
    have hcc0 : constantCoeff ((D.expAlg resXε q : Tε) : MvPowerSeries (Fin g) K) = 0 := by
      let ev0 : Tε →ₐ[K] K := { restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using D.hε.le) with commutes' := fun a ↦ by dsimp only [Tε]; simp }
      have h0 : ev0 (D.expAlg resXε q) = 0 := by
        rw [← AlgHom.comp_apply, D.expAlg_comp ev0 (fun b ↦ norm_restrictedEval₂_le _ _ _ _ b) resXε,
          show (⟨fun i ↦ ev0 (resXε.1 i), _⟩ : {t : Fin g → K // ∀ i, ‖t i‖ ≤ D.ε}) = ⟨0, fun _ ↦ by simpa using D.hε.le⟩ from Subtype.ext <| funext fun i ↦ by change restrictedEval₂ _ _ _ _ ⟨X i, _⟩ = 0; rw [restrictedEval₂_X]; rfl, D.expAlg_zero]; simp [hq]
      have hsingle : HasSum (TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) (D.expAlg resXε q)) (constantCoeff ((D.expAlg resXε q : Tε) : MvPowerSeries (Fin g) K)) := by
        have h00 : TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) (D.expAlg resXε q) 0 = constantCoeff ((D.expAlg resXε q : Tε) : MvPowerSeries (Fin g) K) := by rw [TauCeti.Huber.weightedEvalTerm_def]; simp [coeff_zero_eq_constantCoeff_apply]
        exact h00 ▸ hasSum_single 0 fun t ht ↦ by obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ht; rw [TauCeti.Huber.weightedEvalTerm_def, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
      exact ((hasSum_restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using D.hε.le) (D.expAlg resXε q)).unique hsingle).symm.trans h0
    let evh : Tε →ₐ[K] SwissDisk K := { restrictedEval₂ (algebraMap K (SwissDisk K)) h.1 (fun c ↦ (norm_algebraMap_isom c).le) h.2 with commutes' := fun c ↦ by dsimp only [Tε]; simp }
    have heq : D.expAlg h q = restrictedEval₂ (algebraMap K (SwissDisk K)) h.1 (fun c ↦ (norm_algebraMap_isom c).le) hh ⟨(D.expAlg resXε q : MvPowerSeries (Fin g) K), isRestricted_of_le hη0.le hη_le (D.expAlg resXε q).property⟩ := by
      have hc := D.expAlg_comp evh (fun b ↦ norm_restrictedEval₂_le _ _ _ _ b) resXε
      rw [show (⟨fun i ↦ evh (resXε.1 i), _⟩ : {t : Fin g → SwissDisk K // ∀ i, ‖t i‖ ≤ D.ε}) = h from Subtype.ext <| funext fun i ↦ by change restrictedEval₂ _ _ _ _ ⟨X i, _⟩ = _; rw [restrictedEval₂_X]] at hc
      exact (AlgHom.congr_fun hc q).symm.trans (by change restrictedEval₂ _ _ _ _ _ = _; simp only [restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]; rfl)
    exact (φ_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_left (heq ▸ (norm_restrictedEval₂_le (algebraMap K (SwissDisk K)) h.1 (fun c ↦ (norm_algebraMap_isom c).le) hh _).trans (norm_rescaled_le_of_constantCoeff_zero hη_le (D.expAlg resXε q) hcc0)) (norm_nonneg _))
  have hker_bound (z : S_k ⊗[K] R₀) (hz : id_eps z = 0) : ∃ C ≥ 0, ∀ {η_k : ℝ}, 0 < η_k → η_k ≤ D.ε → ∀ (h : {t : Fin g → SwissDisk K // ∀ i, ‖t i‖ ≤ D.ε}),
      (∀ i, ‖h.1 i‖ ≤ η_k) → ‖Algebra.TensorProduct.lift p₀ (φ.comp (D.expAlg h)) (fun _ _ ↦ Commute.all _ _) z‖ ≤ C * (η_k / D.ε) := by
    obtain ⟨n, a, q, hq, hzeq⟩ := hker_decomp z; rw [hz, TensorProduct.zero_tmul, sub_zero] at hzeq; subst hzeq
    let term (i : Fin n) : ℝ := ‖p₀ (a i)‖ * ‖φ_clm‖ * ‖D.expAlg resXε (q i)‖
    refine ⟨∑ i : Fin n, term i, Finset.sum_nonneg fun _ _ ↦ by positivity, fun {η_k} hη0 hη_le h hh ↦ ?_⟩
    rw [map_sum]; refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (div_nonneg hη0.le D.hε.le)) fun i _ ↦ ?_
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hexp_ker_bound (q i) (hq i) hη0 hη_le h hh) (norm_nonneg _))).trans <|
      (by dsimp only [term]; ring : ‖p₀ (a i)‖ * (‖φ_clm‖ * ((η_k / D.ε) * ‖D.expAlg resXε (q i)‖)) = term i * (η_k / D.ε)) ▸ mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := term) (fun _ _ ↦ by positivity) (Finset.mem_univ i)) (div_nonneg hη0.le D.hε.le)
  obtain ⟨Cf, hCf_nn, hCf⟩ := hker_bound (f - 1) (by rw [map_sub, map_one, hf1, sub_self])
  let r_l (l : κ) : S_k ⊗[K] R₀ := (d_l l).1 - (s_l l ⊗ₜ[K] 1) * (d_l l).2.1
  have hr_l_ker (l : κ) : id_eps (r_l l) = 0 := by rw [show r_l l = (d_l l).1 - (s_l l ⊗ₜ[K] 1) * (d_l l).2.1 from rfl, map_sub, map_mul, h_id_eps_gl, (d_l l).2.2.choose_spec.symm, map_pow, hf1, one_pow, mul_one]; change s_l l - id_eps (s_l l ⊗ₜ[K] 1) = 0; simp [id_eps]
  choose Cl hCl_nn hCl using fun l : κ ↦ hker_bound (r_l l) (hr_l_ker l)
  let Cmax : ℝ := Cf + ∑ l : κ, Cl l; have hCmax_nn : 0 ≤ Cmax := add_nonneg hCf_nn (Finset.sum_nonneg fun _ _ ↦ hCl_nn _)
  let η_k : ℝ := min (D.ε / 2) (D.ε * min (1 / 2) ε_tr / (Cmax + 1))
  have hη0 : 0 < η_k := lt_min (half_pos D.hε) (div_pos (mul_pos D.hε (lt_min (by norm_num) hε_tr)) (by linarith)); have hη_lt : η_k < D.ε := (min_le_left _ _).trans_lt (half_lt_self D.hε)
  have hη_mul (C : ℝ) (hCle : C ≤ Cmax) : C * (η_k / D.ε) ≤ min (1 / 2) ε_tr :=
    (mul_le_mul hCle ((div_le_iff₀ D.hε).mpr ((min_le_right _ _).trans_eq (by ring))) (div_nonneg hη0.le D.hε.le) hCmax_nn).trans <|
      (by ring : Cmax * (min (1 / 2) ε_tr / (Cmax + 1)) = min (1 / 2) ε_tr * (Cmax / (Cmax + 1))) ▸ mul_le_of_le_one_right (le_min (by norm_num) hε_tr.le) ((div_le_one (by linarith)).mpr (by linarith))
  refine ⟨η_k, ⟨hη0, hη_lt⟩, fun h hh ↦ ?_⟩; let pq := Algebra.TensorProduct.lift p₀ (φ.comp (D.expAlg h)) (fun _ _ ↦ Commute.all _ _)
  have hu'_eq : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (u₀ * D.expPt h).left = Spec.map (CommRingCat.ofHom pq.toRingHom) ≫ μ_k := by
    let φ_ov : Over.mk (Spec.algebraMap K B) ⟶ Over.mk (Spec.algebraMap K (SwissDisk K)) := Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by dsimp only [Over.mk_hom, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext φ.commutes)
    have hmul : φ_ov ≫ (u₀ * D.expPt h) = u₀_B * G.pointOfAlgHom (φ.comp (D.expAlg h)) := by rw [MonObj.comp_mul]; congr 1; ext1; change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (D.expAlg h).toRingHom) ≫ G.W₀_affine.fromSpec = Spec.map (CommRingCat.ofHom (φ.toRingHom.comp (D.expAlg h).toRingHom)) ≫ G.W₀_affine.fromSpec; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h1 := congrArg (· ≫ μ[A].left) (specMap_lift_pullbackSpecIso₂' A hUk G.W₀_affine p₀ (φ.comp (D.expAlg h))); rw [← Category.assoc, ← Over.comp_left, ← Hom.mul_def] at h1
    have hpt1 : (Over.homMk (Spec.map (CommRingCat.ofHom p₀.toRingHom) ≫ hUk.fromSpec) (by rw [Category.assoc, A.hom.fromSpec_toSpec hUk, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext p₀.commutes) : Over.mk (Spec.algebraMap K B) ⟶ A) = u₀_B := Over.OverMorphism.ext hp₀_eq
    rw [hpt1] at h1; exact (congrArg Over.Hom.left hmul).trans (by simpa only [μ_k, pq, Category.assoc, GroupChartAtOne.pointOfAlgHom] using h1.symm)
  have hw_lt : ‖1 - pq f‖ < 1 := by rw [norm_sub_rev, show pq f - 1 = pq (f - 1) by simp]; exact (hCf hη0 hη_lt.le h hh).trans_lt ((hη_mul Cf (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hCl_nn _))).trans_lt ((min_le_left _ _).trans_lt (by norm_num)))
  have hu_f : IsUnit (pq f) := by simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hw_lt
  have hinv_le : ‖((hu_f.unit⁻¹ : Bˣ) : B)‖ ≤ 1 := norm_inv_one_sub_le (by change pq f = 1 - (1 - pq f); abel) hw_lt
  let pq_loc : Localization.Away f →ₐ[K] B := IsLocalization.Away.liftAlgHom f hu_f
  have hu'_fac : Spec.map (CommRingCat.ofHom pq_loc.toRingHom) ≫ ι_f = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (u₀ * D.expPt h).left := by
    rw [hu'_eq, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, show pq_loc.toRingHom.comp (algebraMap _ _) = pq.toRingHom by rw [IsLocalization.Away.liftAlgHom_toRingHom]; exact IsLocalization.Away.lift_comp f hu_f]
  refine ⟨hu'_fac ▸ hι_lands.comp _, fun l ↦ ?_⟩
  have htr_u' : L.transition k l (.of B) (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (u₀ * D.expPt h).left) = pq_loc (t_l l) := by rw [← hu'_fac, hL.isLinearSystem.isRegularOn_transition k l (CommRingCat.ofHom pq_loc.toRingHom) ι_f hι_lands]; rfl
  have htr_u₀ : L.transition k l (.of B) (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ u₀.left) = p₀ (s_l l) := by change L.transition k l (.of B) u₀_B.left = _; rw [← hp₀_eq, hL.isLinearSystem.isRegularOn_transition k l (CommRingCat.ofHom p₀.toRingHom) hUk.fromSpec (by simpa using New.landsIn_fromSpec hUk (𝟙 _))]; rfl
  rw [htr_u', htr_u₀]; let n := (d_l l).2.2.choose; have hN : (d_l l).2.1 = f ^ n := (d_l l).2.2.choose_spec.symm
  have hmul_diff : (pq_loc (t_l l) - p₀ (s_l l)) * (hu_f.unit : B) ^ n = pq (r_l l) := by
    have h1 := congrArg pq_loc (hd_l l); have h2 : pq_loc (algebraMap (S_k ⊗[K] R₀) (Localization.Away f) (d_l l).1) = pq (d_l l).1 := IsLocalization.Away.lift_eq f hu_f _
    rw [map_mul, h2, show pq_loc (algebraMap (S_k ⊗[K] R₀) (Localization.Away f) (d_l l).2.1) = (hu_f.unit : B) ^ n by rw [hN, map_pow, map_pow, show pq_loc (algebraMap _ _ f) = pq f from IsLocalization.Away.lift_eq f hu_f f]; rfl] at h1
    rw [sub_mul, h1, show pq (r_l l) = pq (d_l l).1 - p₀ (s_l l) * (hu_f.unit : B) ^ n by simp only [r_l, map_sub, map_mul, hN, map_pow, pq, Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl]
  rw [show pq_loc (t_l l) - p₀ (s_l l) = pq (r_l l) * ((hu_f.unit⁻¹ : Bˣ) : B) ^ n by rw [← hmul_diff, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]]
  exact (norm_mul_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _) (by cases n with | zero => simp | succ n => exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) hinv_le))).trans <|
    (hCl l hη0 hη_lt.le h hh).trans <| hη_mul (Cl l) ((Finset.single_le_sum (f := Cl) (fun _ _ ↦ hCl_nn _) (Finset.mem_univ l)).trans (le_add_of_nonneg_left hCf_nn)) |>.trans (min_le_right _ _)

/-- **Fixed-Disk Perturbed Projective Coordinates**: small perturbations `u₀ * D.expPt h` of
`u₀ : Spec (SwissDisk K) ⟶ A` with global projective coordinates `F₀` have global homogeneous
coordinates `F' : κ → SwissDisk K` with `Ideal.span (Set.range F') = ⊤` and `‖F' j - F₀ j‖ ≤ ε_proj`. -/
theorem exists_disk_perturbed_coords (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) (D : AnalyticGroupLogData K g A G)
    (u₀ : Over.mk (Spec.algebraMap K (SwissDisk K)) ⟶ A) (F₀ : κ → SwissDisk K) (hF₀_span : Ideal.span (Set.range F₀) = ⊤)
    (hF₀_coords : ∀ (B : Type) [CommRing B] (ψ : SwissDisk K →+* B), L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₀.left) (fun j ↦ ψ (F₀ j)))
    {ε_proj : ℝ} (hε : 0 < ε_proj) :
    ∃ η_disk ∈ Set.Ioo (0 : ℝ) D.ε, ∀ (h : {t : Fin g → SwissDisk K // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖h.1 i‖ ≤ η_disk) →
      ∃ F' : κ → SwissDisk K, Ideal.span (Set.range F') = ⊤ ∧ (∀ j : κ, ‖F' j - F₀ j‖ ≤ ε_proj) ∧
        ∀ (B : Type) [CommRing B] (ψ : SwissDisk K →+* B), L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ (u₀ * D.expPt h).left) (fun j ↦ ψ (F' j)) := by
  classical
  let B₀ := SwissDisk K; have hB₀ : IsAffinoidAlgebra K B₀ := isAffinoidAlgebra_tate
  have _ : Fact (IsAffinoidAlgebra K B₀) := ⟨hB₀⟩; have _ : IsNoetherianRing B₀ := hB₀.isNoetherianRing; have _ : IsProper A.hom := hL.isProper
  let T : Finset B₀ := Finset.univ.image F₀; have hT_span : Ideal.span (T : Set B₀) = ⊤ := (show (T : Set B₀) = Set.range F₀ by ext a; simp [T]).symm ▸ hF₀_span
  have hT : T.Nonempty := by by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.coe_empty, Ideal.span_empty] at hT_span; exact one_ne_zero (Ideal.mem_bot.mp (hT_span.symm ▸ Submodule.mem_top : (1 : B₀) ∈ ⊥))
  let idx (t : T) : κ := (Finset.mem_image.mp t.2).choose; have hidx (t : T) : F₀ (idx t) = t.1 := (Finset.mem_image.mp t.2).choose_spec.2
  have _ : Nonempty T := hT.to_subtype; have _ : Nonempty κ := ⟨idx ⟨hT.choose, hT.choose_spec⟩⟩
  let V : T → AffinoidSubdomain K B₀ := standardRational hB₀ hT_span
  let _ (U : AffinoidSubdomain K B₀) : NormedCommRing U.sections := U.isAffinoidAlgebra.residueNormedCommRing; let _ (U : AffinoidSubdomain K B₀) : NormedAlgebra K U.sections := U.isAffinoidAlgebra.residueNormedAlgebra
  have _ (U : AffinoidSubdomain K B₀) : IsUltrametricDist U.sections := U.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have _ (U : AffinoidSubdomain K B₀) : CompleteSpace U.sections := U.isAffinoidAlgebra.completeSpace_residueNormedCommRing; have _ (U : AffinoidSubdomain K B₀) : IsNoetherianRing U.sections := U.isAffinoidAlgebra.isNoetherianRing
  have hunit_t (t : T) : IsUnit ((V t).toSections (F₀ (idx t))) := by
    rw [hidx t]; let f_vec : Fin T.card → B₀ := fun i ↦ (T.equivFin.symm i).1
    have hsp : Ideal.span (insert t.1 (Set.range f_vec)) = ⊤ := by rw [show Set.range f_vec = (T : Set B₀) from Set.ext fun a ↦ ⟨by rintro ⟨i, rfl⟩; exact (T.equivFin.symm i).2, fun ha ↦ ⟨T.equivFin ⟨a, ha⟩, by simp [f_vec]⟩⟩, Set.insert_eq_of_mem t.2, hT_span]
    have hV_coe : (V t : Set (MaximalSpectrum B₀)) = rationalDomain K t.1 f_vec := AffinoidSubdomain.coe_rational hB₀ _
    let e_t := (V t).sectionsAlgEquiv (hV_coe.symm ▸ RationalFraction.isAffinoidSubdomainMap hB₀ hsp)
    have hu : IsUnit (e_t ((V t).toSections t.1)) := by dsimp only [e_t]; rw [(V t).sectionsAlgEquiv_toSections _ t.1]; exact RationalFraction.isUnit_algebraMap hsp
    simpa using hu.map e_t.symm.toMonoidHom
  let u₀_t (t : T) : ((V t).sections)ˣ := (hunit_t t).unit; let u₀_V (t : T) := Spec.map (CommRingCat.ofHom (V t).toSections.toRingHom) ≫ u₀.left
  have hlands₀ (t : T) : New.LandsIn (u₀_V t) (L.opens (idx t)) := ((hF₀_coords (V t).sections (V t).toSections.toRingHom).landsIn_iff_isUnit (idx t)).mpr (hunit_t t)
  let r₀ (t : T) (l : κ) : (V t).sections := L.transition (idx t) l (.of (V t).sections) (u₀_V t)
  have hr₀_mul (t : T) (l : κ) : (u₀_t t : (V t).sections) * r₀ t l = (V t).toSections (F₀ l) := by rw [mul_comm]; exact (hF₀_coords (V t).sections (V t).toSections.toRingHom).transition_mul_eq (hunit_t t) l
  obtain ⟨C_disk, hC_disk_pos, hC_disk⟩ := exists_bounded_splitting_cocycle_of_standardCover hT hT_span V (mem_standardRational hB₀ hT_span)
  let resCLM {U₁ U₂ : AffinoidSubdomain K B₀} (hle : U₁ ≤ U₂) : U₂.sections →L[K] U₁.sections := { (AffinoidSubdomain.restrict hle).toLinearMap with cont := U₁.isAffinoidAlgebra.continuous_algHom (AffinoidSubdomain.restrict hle) }
  let ρL (t₁ t₂ : T) := AffinoidSubdomain.restrict (inf_le_left : V t₁ ⊓ V t₂ ≤ V t₁); let ρR (t₁ t₂ : T) := AffinoidSubdomain.restrict (inf_le_right : V t₁ ⊓ V t₂ ≤ V t₂)
  let ρ12 (t₁ t₂ t₃ : T) := AffinoidSubdomain.restrict (inf_le_left : V t₁ ⊓ V t₂ ⊓ V t₃ ≤ V t₁ ⊓ V t₂)
  let ρ23 (t₁ t₂ t₃ : T) := AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : V t₁ ⊓ V t₂ ⊓ V t₃ ≤ V t₂ ⊓ V t₃)
  let ρ13 (t₁ t₂ t₃ : T) := AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : V t₁ ⊓ V t₂ ⊓ V t₃ ≤ V t₁ ⊓ V t₃)
  let d0 : (∀ t : T, (V t).sections) →L[K] (∀ p : T × T, (V p.1 ⊓ V p.2).sections) := ContinuousLinearMap.pi fun p ↦ (resCLM inf_le_left).comp (ContinuousLinearMap.proj p.1) - (resCLM inf_le_right).comp (ContinuousLinearMap.proj p.2)
  have _ : CompleteSpace (LinearMap.ker d0.toLinearMap) := (isClosed_singleton.preimage d0.continuous).completeSpace_coe
  let ι_Z : B₀ →L[K] LinearMap.ker d0.toLinearMap := (ContinuousLinearMap.pi fun t ↦ { (V t).toSections.toLinearMap with cont := (V t).isAffinoidAlgebra.continuous_algHom (V t).toSections }).codRestrict _ fun a ↦ funext fun p ↦ by change ρL p.1 p.2 ((V p.1).toSections a) - ρR p.1 p.2 ((V p.2).toSections a) = 0; rw [AffinoidSubdomain.restrict_toSections, AffinoidSubdomain.restrict_toSections, sub_self]
  obtain ⟨C_glue, hC_glue_pos, hC_glue_pre⟩ := ι_Z.exists_preimage_norm_le fun ⟨s, hs⟩ ↦ let ⟨a, ha, _⟩ := existsUnique_gluing_of_standardCover hT hT_span V (mem_standardRational hB₀ hT_span) s fun t₁ t₂ ↦ sub_eq_zero.mp (congrFun hs (t₁, t₂)); ⟨a, Subtype.ext (funext ha)⟩
  have hC_glue (a : B₀) {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ t : T, ‖(V t).toSections a‖ ≤ δ) : ‖a‖ ≤ C_glue * δ := by
    obtain ⟨a', ha'_eq, ha'_norm⟩ := hC_glue_pre (ι_Z a)
    have ha_eq : a' = a := (existsUnique_gluing_of_standardCover hT hT_span V (mem_standardRational hB₀ hT_span) (fun t ↦ (V t).toSections a) (fun _ _ ↦ by rw [AffinoidSubdomain.restrict_toSections, AffinoidSubdomain.restrict_toSections])).unique (fun t ↦ congrFun (congrArg Subtype.val ha'_eq) t) (fun _ ↦ rfl)
    rw [← ha_eq]; exact ha'_norm.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hδ).mpr ha) hC_glue_pos.le)
  let f2 (p : T × T) : ℝ := max ‖resCLM (inf_le_left : V p.1 ⊓ V p.2 ≤ V p.1)‖ ‖resCLM (inf_le_right : V p.1 ⊓ V p.2 ≤ V p.2)‖
  let f3 (q : T × T × T) : ℝ := max ‖resCLM (inf_le_left : V q.1 ⊓ V q.2.1 ⊓ V q.2.2 ≤ V q.1 ⊓ V q.2.1)‖ (max ‖resCLM (le_inf (inf_le_left.trans inf_le_right) inf_le_right : V q.1 ⊓ V q.2.1 ⊓ V q.2.2 ≤ V q.2.1 ⊓ V q.2.2)‖ ‖resCLM (le_inf (inf_le_left.trans inf_le_left) inf_le_right : V q.1 ⊓ V q.2.1 ⊓ V q.2.2 ≤ V q.1 ⊓ V q.2.2)‖)
  let M_res : ℝ := max 1 (max (⨆ p, f2 p) (⨆ q, f3 q)); have hM_res1 : 1 ≤ M_res := le_max_left _ _; have hM_res_pos : 0 < M_res := zero_lt_one.trans_le hM_res1
  have hresL_le (t₁ t₂ : T) (x : (V t₁).sections) : ‖ρL t₁ t₂ x‖ ≤ M_res * ‖x‖ := ((resCLM _).le_opNorm x).trans <| mul_le_mul_of_nonneg_right ((le_max_left _ _ : _ ≤ f2 (t₁, t₂)).trans ((le_ciSup (Set.finite_range f2).bddAbove (t₁, t₂)).trans ((le_max_left _ _).trans (le_max_right _ _)))) (norm_nonneg x)
  have hresR_le (t₁ t₂ : T) (x : (V t₂).sections) : ‖ρR t₁ t₂ x‖ ≤ M_res * ‖x‖ := ((resCLM _).le_opNorm x).trans <| mul_le_mul_of_nonneg_right ((le_max_right _ _ : _ ≤ f2 (t₁, t₂)).trans ((le_ciSup (Set.finite_range f2).bddAbove (t₁, t₂)).trans ((le_max_left _ _).trans (le_max_right _ _)))) (norm_nonneg x)
  have hres12_le (t₁ t₂ t₃ : T) (x : (V t₁ ⊓ V t₂).sections) : ‖ρ12 t₁ t₂ t₃ x‖ ≤ M_res * ‖x‖ := ((resCLM _).le_opNorm x).trans <| mul_le_mul_of_nonneg_right ((le_max_left _ _ : _ ≤ f3 (t₁, t₂, t₃)).trans ((le_ciSup (Set.finite_range f3).bddAbove (t₁, t₂, t₃)).trans ((le_max_right _ _).trans (le_max_right _ _)))) (norm_nonneg x)
  have hres23_le (t₁ t₂ t₃ : T) (x : (V t₂ ⊓ V t₃).sections) : ‖ρ23 t₁ t₂ t₃ x‖ ≤ M_res * ‖x‖ := ((resCLM _).le_opNorm x).trans <| mul_le_mul_of_nonneg_right (((le_max_left _ _).trans (le_max_right _ _) : _ ≤ f3 (t₁, t₂, t₃)).trans ((le_ciSup (Set.finite_range f3).bddAbove (t₁, t₂, t₃)).trans ((le_max_right _ _).trans (le_max_right _ _)))) (norm_nonneg x)
  have hres13_le (t₁ t₂ t₃ : T) (x : (V t₁ ⊓ V t₃).sections) : ‖ρ13 t₁ t₂ t₃ x‖ ≤ M_res * ‖x‖ := ((resCLM _).le_opNorm x).trans <| mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _) : _ ≤ f3 (t₁, t₂, t₃)).trans ((le_ciSup (Set.finite_range f3).bddAbove (t₁, t₂, t₃)).trans ((le_max_right _ _).trans (le_max_right _ _)))) (norm_nonneg x)
  let fF (t : T) : ℝ := max ‖((u₀_t t)⁻¹ : ((V t).sections)ˣ).val‖ (⨆ l : κ, ‖(V t).toSections (F₀ l)‖); let M_F : ℝ := max 1 (⨆ t, fF t); have hM_F_pos : 0 < M_F := zero_lt_one.trans_le (le_max_left _ _)
  have hF_le (t : T) (l : κ) : ‖(V t).toSections (F₀ l)‖ ≤ M_F := (le_ciSup (Set.finite_range _).bddAbove l).trans ((le_max_right _ _ : _ ≤ fF t).trans ((le_ciSup (Set.finite_range fF).bddAbove t).trans (le_max_right _ _)))
  have huinv_le (t : T) : ‖((u₀_t t)⁻¹ : ((V t).sections)ˣ).val‖ ≤ M_F := (le_max_left _ _ : _ ≤ fF t).trans ((le_ciSup (Set.finite_range fF).bddAbove t).trans (le_max_right _ _))
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : κ → B₀, ∑ l : κ, w₀ l * F₀ l = 1 := by
    obtain ⟨m, c, g_el, hsum⟩ := Submodule.mem_span_set'.mp (show (1 : B₀) ∈ Ideal.span (Set.range F₀) by rw [hF₀_span]; trivial)
    choose idx_g hidx_g using fun i : Fin m ↦ (g_el i).2; refine ⟨fun l ↦ ∑ i : Fin m, if idx_g i = l then c i else 0, ?_⟩; simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]; simpa [hidx_g, smul_eq_mul] using hsum
  let M_w : ℝ := 1 + ∑ l : κ, ‖w₀ l‖; have hM_w_pos : 0 < M_w := by positivity
  let ε_eff : ℝ := min ε_proj (1 / (2 * M_w)); have hε_eff : 0 < ε_eff := lt_min hε (by positivity); let r_exp : ℝ := torusExpRadius K 1; have hr_exp : 0 < r_exp := torusExpRadius_pos
  let δ_w : ℝ := min (r_exp / (M_res * (C_disk + 1))) (ε_eff / (C_glue * (C_disk + 1) * M_F)); have hδ_w_pos : 0 < δ_w := by positivity
  let ε_tr : ℝ := min 1 (min (δ_w / (M_res ^ 3 * M_F ^ 2)) (ε_eff / (C_glue * M_F))); have hε_tr_pos : 0 < ε_tr := by positivity
  have hstay (t : T) : ∃ η_t ∈ Set.Ioo (0 : ℝ) D.ε, ∀ (h : {t : Fin g → SwissDisk K // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖h.1 i‖ ≤ η_t) →
      let u'_B := Spec.map (CommRingCat.ofHom (V t).toSections.toRingHom) ≫ (u₀ * D.expPt h).left; New.LandsIn u'_B (L.opens (idx t)) ∧ ∀ l : κ, ‖L.transition (idx t) l (.of (V t).sections) u'_B - r₀ t l‖ ≤ ε_tr := by
    by_cases hnt : Nontrivial (V t).sections
    · have _ := normOneClass_residueNormedCommRing (V t).isAffinoidAlgebra; exact exists_fixed_chart_mul_stay A L hL G D u₀ (V t).toSections ((V t).isAffinoidAlgebra.continuous_algHom (V t).toSections) (idx t) (hlands₀ t) hε_tr_pos
    · rw [not_nontrivial_iff_subsingleton] at hnt; exact ⟨D.ε / 2, ⟨half_pos D.hε, half_lt_self D.hε⟩, fun _ _ ↦ ⟨fun x _ ↦ (x.isPrime.ne_top (Subsingleton.elim x.asIdeal ⊤)).elim, fun _ ↦ by rw [Subsingleton.elim (_ - _) 0, norm_zero]; exact hε_tr_pos.le⟩⟩
  choose η_t hη_t_mem hη_t using hstay; obtain ⟨t_min, _, ht_min⟩ := Finset.exists_min_image Finset.univ η_t ⟨⟨hT.choose, hT.choose_spec⟩, Finset.mem_univ _⟩
  refine ⟨η_t t_min, hη_t_mem t_min, fun h hh ↦ ?_⟩; have hpert (t : T) := hη_t t h fun i ↦ (hh i).trans (ht_min t (Finset.mem_univ t))
  let u' := (u₀ * D.expPt h).left; let u'_V (t : T) := Spec.map (CommRingCat.ofHom (V t).toSections.toRingHom) ≫ u'; have hlands' (t : T) : New.LandsIn (u'_V t) (L.opens (idx t)) := (hpert t).1
  let r' (t : T) (l : κ) : (V t).sections := L.transition (idx t) l (.of (V t).sections) (u'_V t); have hr'_diff (t : T) (l : κ) : ‖r' t l - r₀ t l‖ ≤ ε_tr := (hpert t).2 l
  let g' (t : T) (l : κ) : (V t).sections := (u₀_t t : (V t).sections) * r' t l
  have hg'_diff (t : T) (l : κ) : ‖g' t l - (V t).toSections (F₀ l)‖ ≤ M_F * ε_tr := by rw [← hr₀_mul t l, show g' t l - (u₀_t t : (V t).sections) * r₀ t l = (u₀_t t : (V t).sections) * (r' t l - r₀ t l) by ring]; exact (norm_mul_le _ _).trans (mul_le_mul (hF_le t (idx t)) (hr'_diff t l) (norm_nonneg _) hM_F_pos.le)
  have hg'_norm (t : T) (l : κ) : ‖g' t l‖ ≤ M_F := by rw [show g' t l = (V t).toSections (F₀ l) + (g' t l - (V t).toSections (F₀ l)) by abel]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF_le t l) ((hg'_diff t l).trans (mul_le_of_le_one_right hM_F_pos.le (min_le_left _ _))))
  let w (t₁ t₂ : T) : (V t₁ ⊓ V t₂).sections := ρL t₁ t₂ (u₀_t t₁ : (V t₁).sections) * ρR t₁ t₂ ((u₀_t t₂)⁻¹ : ((V t₂).sections)ˣ).val * ρL t₁ t₂ (r' t₁ (idx t₂))
  have hw_sub_one (t₁ t₂ : T) : ‖w t₁ t₂ - 1‖ ≤ δ_w := by
    have hw₀ : ρL t₁ t₂ (u₀_t t₁ : (V t₁).sections) * ρR t₁ t₂ ((u₀_t t₂)⁻¹ : ((V t₂).sections)ˣ).val * ρL t₁ t₂ (r₀ t₁ (idx t₂)) = 1 := by rw [mul_right_comm, ← map_mul, hr₀_mul t₁ (idx t₂), AffinoidSubdomain.restrict_toSections, ← AffinoidSubdomain.restrict_toSections (inf_le_right : V t₁ ⊓ V t₂ ≤ V t₂), show (V t₂).toSections (F₀ (idx t₂)) = (u₀_t t₂ : (V t₂).sections) from rfl, ← map_mul, Units.mul_inv, map_one]
    rw [show w t₁ t₂ - 1 = ρL t₁ t₂ (u₀_t t₁ : (V t₁).sections) * ρR t₁ t₂ ((u₀_t t₂)⁻¹ : ((V t₂).sections)ˣ).val * ρL t₁ t₂ (r' t₁ (idx t₂) - r₀ t₁ (idx t₂)) by rw [map_sub, ← hw₀]; dsimp only [w]; ring]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans <| (mul_le_mul (mul_le_mul ((hresL_le t₁ t₂ _).trans (mul_le_mul_of_nonneg_left (hF_le t₁ (idx t₁)) hM_res_pos.le)) ((hresR_le t₁ t₂ _).trans (mul_le_mul_of_nonneg_left (huinv_le t₂) hM_res_pos.le)) (norm_nonneg _) (by positivity)) ((hresL_le t₁ t₂ _).trans (mul_le_mul_of_nonneg_left (hr'_diff t₁ (idx t₂)) hM_res_pos.le)) (norm_nonneg _) (by positivity)).trans <|
      (by ring : (M_res * M_F) * (M_res * M_F) * (M_res * ε_tr) = M_res ^ 3 * M_F ^ 2 * ε_tr) ▸ (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hδ_w_r_exp : δ_w ≤ r_exp := (min_le_left _ _).trans ((div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right hr_exp.le (by nlinarith)))
  have hMδ_w_r_exp : M_res * δ_w ≤ r_exp := (mul_le_mul_of_nonneg_left (min_le_left _ _) hM_res_pos.le).trans <| (by field_simp [hM_res_pos.ne'] : M_res * (r_exp / (M_res * (C_disk + 1))) = r_exp / (C_disk + 1)) ▸ div_le_self hr_exp.le (by linarith)
  have hr'_sec (t₁ t₂ : T) (l : κ) : ρL t₁ t₂ (r' t₁ l) = ρL t₁ t₂ (r' t₁ (idx t₂)) * ρR t₁ t₂ (r' t₂ l) := by
    let φ₁ := CommRingCat.ofHom (ρL t₁ t₂).toRingHom; let φ₂ := CommRingCat.ofHom (ρR t₁ t₂).toRingHom
    have h12 : Spec.map φ₁ ≫ u'_V t₁ = Spec.map φ₂ ≫ u'_V t₂ := by dsimp only [u'_V]; rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 3; exact RingHom.ext fun a ↦ by change ρL t₁ t₂ ((V t₁).toSections a) = ρR t₁ t₂ ((V t₂).toSections a); rw [AffinoidSubdomain.restrict_toSections, AffinoidSubdomain.restrict_toSections]
    change φ₁ (r' t₁ l) = φ₁ (r' t₁ (idx t₂)) * φ₂ (r' t₂ l); rw [← hL.isLinearSystem.isRegularOn_transition (idx t₁) l φ₁ (u'_V t₁) (hlands' t₁), ← hL.isLinearSystem.isRegularOn_transition (idx t₁) (idx t₂) φ₁ (u'_V t₁) (hlands' t₁), ← hL.isLinearSystem.isRegularOn_transition (idx t₂) l φ₂ (u'_V t₂) (hlands' t₂), ← h12]
    exact (hL.isLinearSystem.isSection l).2 (idx t₁) (idx t₂) _ _ ((hlands' t₁).comp _) (h12 ▸ (hlands' t₂).comp _)
  have hg'_overlap (t₁ t₂ : T) (l : κ) : ρL t₁ t₂ (g' t₁ l) = w t₁ t₂ * ρR t₁ t₂ (g' t₂ l) := by
    dsimp only [g', w]; rw [map_mul, map_mul, hr'_sec t₁ t₂ l]; have hinv : ρR t₁ t₂ ((u₀_t t₂)⁻¹ : ((V t₂).sections)ˣ).val * ρR t₁ t₂ (u₀_t t₂ : (V t₂).sections) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    calc _ = (ρL t₁ t₂ (u₀_t t₁ : (V t₁).sections) * ρL t₁ t₂ (r' t₁ (idx t₂))) * (ρR t₁ t₂ ((u₀_t t₂)⁻¹ : ((V t₂).sections)ˣ).val * ρR t₁ t₂ (u₀_t t₂ : (V t₂).sections)) * ρR t₁ t₂ (r' t₂ l) := by rw [hinv, mul_one, mul_assoc]
      _ = _ := by ring
  let c (t₁ t₂ : T) : (V t₁ ⊓ V t₂).sections := if hnt : Nontrivial (V t₁ ⊓ V t₂).sections then letI := normOneClass_residueNormedCommRing (V t₁ ⊓ V t₂).isAffinoidAlgebra; mulLog1p (K := K) (w t₁ t₂ - 1) ((hw_sub_one t₁ t₂).trans hδ_w_r_exp) else 0
  have hc_norm (t₁ t₂ : T) : ‖c t₁ t₂‖ ≤ δ_w := by
    dsimp only [c]; split_ifs with hnt
    · have _ := normOneClass_residueNormedCommRing (V t₁ ⊓ V t₂).isAffinoidAlgebra; exact (norm_mulLog1p_le_norm _ _).trans (hw_sub_one t₁ t₂)
    · rw [norm_zero]; exact hδ_w_pos.le
  have hc_cocycle (t₁ t₂ t₃ : T) : ρ12 t₁ t₂ t₃ (c t₁ t₂) + ρ23 t₁ t₂ t₃ (c t₂ t₃) = ρ13 t₁ t₂ t₃ (c t₁ t₃) := by
    by_cases hnt3 : Nontrivial (V t₁ ⊓ V t₂ ⊓ V t₃).sections
    · have _ := normOneClass_residueNormedCommRing (V t₁ ⊓ V t₂ ⊓ V t₃).isAffinoidAlgebra
      have hnt12 := (ρ12 t₁ t₂ t₃).toRingHom.domain_nontrivial; have hnt23 := (ρ23 t₁ t₂ t₃).toRingHom.domain_nontrivial; have hnt13 := (ρ13 t₁ t₂ t₃).toRingHom.domain_nontrivial
      have _ := normOneClass_residueNormedCommRing (V t₁ ⊓ V t₂).isAffinoidAlgebra; have _ := normOneClass_residueNormedCommRing (V t₂ ⊓ V t₃).isAffinoidAlgebra; have _ := normOneClass_residueNormedCommRing (V t₁ ⊓ V t₃).isAffinoidAlgebra
      have h12_r : ‖ρ12 t₁ t₂ t₃ (w t₁ t₂ - 1)‖ ≤ r_exp := (hres12_le t₁ t₂ t₃ _).trans ((mul_le_mul_of_nonneg_left (hw_sub_one t₁ t₂) hM_res_pos.le).trans hMδ_w_r_exp)
      have h23_r : ‖ρ23 t₁ t₂ t₃ (w t₂ t₃ - 1)‖ ≤ r_exp := (hres23_le t₁ t₂ t₃ _).trans ((mul_le_mul_of_nonneg_left (hw_sub_one t₂ t₃) hM_res_pos.le).trans hMδ_w_r_exp)
      have h13_r : ‖ρ13 t₁ t₂ t₃ (w t₁ t₃ - 1)‖ ≤ r_exp := (hres13_le t₁ t₂ t₃ _).trans ((mul_le_mul_of_nonneg_left (hw_sub_one t₁ t₃) hM_res_pos.le).trans hMδ_w_r_exp)
      have hmul_w : ρ12 t₁ t₂ t₃ (w t₁ t₂) * ρ23 t₁ t₂ t₃ (w t₂ t₃) = ρ13 t₁ t₂ t₃ (w t₁ t₃) := by
        have hsec := congrArg (ρ12 t₁ t₂ t₃) (hr'_sec t₁ t₂ (idx t₃)); dsimp only [w, ρL, ρR, ρ12, ρ23, ρ13] at hsec ⊢; simp only [map_mul, ← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp] at hsec ⊢
        have hinv2 : AffinoidSubdomain.restrict (inf_le_left.trans inf_le_right : V t₁ ⊓ V t₂ ⊓ V t₃ ≤ V t₂) ((u₀_t t₂)⁻¹ : ((V t₂).sections)ˣ).val * AffinoidSubdomain.restrict (inf_le_left.trans inf_le_right : V t₁ ⊓ V t₂ ⊓ V t₃ ≤ V t₂) (u₀_t t₂ : (V t₂).sections) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
        calc _ = AffinoidSubdomain.restrict _ (u₀_t t₁ : (V t₁).sections) * AffinoidSubdomain.restrict _ ((u₀_t t₃)⁻¹ : ((V t₃).sections)ˣ).val * (AffinoidSubdomain.restrict (inf_le_left.trans inf_le_right : V t₁ ⊓ V t₂ ⊓ V t₃ ≤ V t₂) ((u₀_t t₂)⁻¹ : ((V t₂).sections)ˣ).val * AffinoidSubdomain.restrict _ (u₀_t t₂ : (V t₂).sections)) * (AffinoidSubdomain.restrict _ (r' t₁ (idx t₂)) * AffinoidSubdomain.restrict _ (r' t₂ (idx t₃))) := by ring
          _ = _ := by rw [hinv2, mul_one, ← hsec]
      have hsum_w : ρ12 t₁ t₂ t₃ (w t₁ t₂ - 1) + ρ23 t₁ t₂ t₃ (w t₂ t₃ - 1) + ρ12 t₁ t₂ t₃ (w t₁ t₂ - 1) * ρ23 t₁ t₂ t₃ (w t₂ t₃ - 1) = ρ13 t₁ t₂ t₃ (w t₁ t₃ - 1) := by simp only [map_sub, map_one]; linear_combination hmul_w
      simp only [c, hnt12, hnt23, hnt13, ↓reduceDIte, mulLog1p]
      rw [map_restrictedEval₂_oneDim_cont (ρ12 t₁ t₂ t₃) ((V t₁ ⊓ V t₂ ⊓ V t₃).isAffinoidAlgebra.continuous_algHom _) (torusLogSeries K) _ h12_r,
          map_restrictedEval₂_oneDim_cont (ρ23 t₁ t₂ t₃) ((V t₁ ⊓ V t₂ ⊓ V t₃).isAffinoidAlgebra.continuous_algHom _) (torusLogSeries K) _ h23_r,
          map_restrictedEval₂_oneDim_cont (ρ13 t₁ t₂ t₃) ((V t₁ ⊓ V t₂ ⊓ V t₃).isAffinoidAlgebra.continuous_algHom _) (torusLogSeries K) _ h13_r]
      exact (mulLog1p_mul (K := K) h12_r h23_r (by rwa [hsum_w])).symm.trans (by congr 1)
    · rw [not_nontrivial_iff_subsingleton] at hnt3; exact Subsingleton.elim _ _
  obtain ⟨α, hα_split, hα_norm⟩ := hC_disk c hc_cocycle
  have hα_le (t : T) : ‖α t‖ ≤ C_disk * δ_w := (hα_norm t).trans <| mul_le_mul_of_nonneg_left (ciSup_le fun p ↦ hc_norm p.1 p.2) hC_disk_pos.le
  have hMα_r_exp (t : T) : M_res * ‖-α t‖ ≤ r_exp := by rw [norm_neg]; exact (mul_le_mul_of_nonneg_left ((hα_le t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_disk_pos.le)) hM_res_pos.le).trans <| (by field_simp [hM_res_pos.ne'] : M_res * (C_disk * (r_exp / (M_res * (C_disk + 1)))) = r_exp * (C_disk / (C_disk + 1))) ▸ mul_le_of_le_one_right hr_exp.le ((div_le_one (by linarith)).mpr (by linarith))
  have hα_r_exp (t : T) : ‖-α t‖ ≤ r_exp := (le_mul_of_one_le_left (norm_nonneg _) hM_res1).trans (hMα_r_exp t)
  let v (t : T) : (V t).sections := if hnt : Nontrivial (V t).sections then letI := normOneClass_residueNormedCommRing (V t).isAffinoidAlgebra; 1 + mulExp1m (K := K) (-α t) (hα_r_exp t) else 0
  have hv_unit (t : T) : IsUnit (v t) := by
    dsimp only [v]; split_ifs with hnt
    · have _ := normOneClass_residueNormedCommRing (V t).isAffinoidAlgebra; exact isUnit_one_add_mulExp1m _ _
    · rw [not_nontrivial_iff_subsingleton] at hnt; exact isUnit_of_subsingleton _
  have hv_sub_one (t : T) : ‖v t - 1‖ ≤ C_disk * δ_w := by
    dsimp only [v]; split_ifs with hnt
    · have _ := normOneClass_residueNormedCommRing (V t).isAffinoidAlgebra; rw [add_sub_cancel_left]; exact (norm_mulExp1m_le_norm _ _).trans (by rw [norm_neg]; exact hα_le t)
    · rw [not_nontrivial_iff_subsingleton] at hnt; rw [Subsingleton.elim (0 - 1 : (V t).sections) 0, norm_zero]; positivity
  have hv_overlap (t₁ t₂ : T) : ρL t₁ t₂ (v t₁) * w t₁ t₂ = ρR t₁ t₂ (v t₂) := by
    by_cases hnt12 : Nontrivial (V t₁ ⊓ V t₂).sections
    · have _ := normOneClass_residueNormedCommRing (V t₁ ⊓ V t₂).isAffinoidAlgebra; have hnt1 := (ρL t₁ t₂).toRingHom.domain_nontrivial; have hnt2 := (ρR t₁ t₂).toRingHom.domain_nontrivial
      have _ := normOneClass_residueNormedCommRing (V t₁).isAffinoidAlgebra; have _ := normOneClass_residueNormedCommRing (V t₂).isAffinoidAlgebra
      have hL_r : ‖ρL t₁ t₂ (-α t₁)‖ ≤ r_exp := (hresL_le t₁ t₂ _).trans (hMα_r_exp t₁); have hR_r : ‖ρR t₁ t₂ (-α t₂)‖ ≤ r_exp := (hresR_le t₁ t₂ _).trans (hMα_r_exp t₂)
      have hw_exp : w t₁ t₂ = 1 + mulExp1m (K := K) (c t₁ t₂) ((hc_norm t₁ t₂).trans hδ_w_r_exp) := by simp only [c, hnt12, ↓reduceDIte, mulExp1m_mulLog1p]; ring
      simp only [v, hnt1, hnt2, ↓reduceDIte, map_add, map_one, mulExp1m]
      rw [map_restrictedEval₂_oneDim_cont (ρL t₁ t₂) ((V t₁ ⊓ V t₂).isAffinoidAlgebra.continuous_algHom _) (torusExpSeries K 1 0) _ hL_r,
          map_restrictedEval₂_oneDim_cont (ρR t₁ t₂) ((V t₁ ⊓ V t₂).isAffinoidAlgebra.continuous_algHom _) (torusExpSeries K 1 0) _ hR_r, hw_exp]
      change (1 + mulExp1m (ρL t₁ t₂ (-α t₁)) hL_r) * (1 + mulExp1m (c t₁ t₂) _) = 1 + mulExp1m (ρR t₁ t₂ (-α t₂)) hR_r
      rw [← mulExp1m_add hL_r ((hc_norm t₁ t₂).trans hδ_w_r_exp)]; congr 2; rw [← hα_split t₁ t₂]; change ρL t₁ t₂ (-α t₁) + (ρL t₁ t₂ (α t₁) - ρR t₁ t₂ (α t₂)) = ρR t₁ t₂ (-α t₂); simp [map_neg]; abel
    · rw [not_nontrivial_iff_subsingleton] at hnt12; exact Subsingleton.elim _ _
  have hglue (l : κ) : ∃! f : B₀, ∀ t : T, (V t).toSections f = v t * g' t l :=
    existsUnique_gluing_of_standardCover hT hT_span V (mem_standardRational hB₀ hT_span) (fun t ↦ v t * g' t l) fun t₁ t₂ ↦ by change ρL t₁ t₂ (v t₁ * g' t₁ l) = ρR t₁ t₂ (v t₂ * g' t₂ l); rw [map_mul, hg'_overlap t₁ t₂ l, ← mul_assoc, hv_overlap t₁ t₂, ← map_mul]
  let F' (l : κ) : B₀ := (hglue l).exists.choose; have hF'_eq (l : κ) (t : T) : (V t).toSections (F' l) = v t * g' t l := (hglue l).exists.choose_spec t
  have hF'_diff_eff (l : κ) : ‖F' l - F₀ l‖ ≤ ε_eff := by
    refine (hC_glue (F' l - F₀ l) (div_nonneg hε_eff.le hC_glue_pos.le) fun t ↦ ?_).trans_eq (mul_div_cancel₀ _ hC_glue_pos.ne')
    rw [map_sub, hF'_eq l t, show v t * g' t l - (V t).toSections (F₀ l) = (v t - 1) * g' t l + (g' t l - (V t).toSections (F₀ l)) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact ((norm_mul_le _ _).trans (mul_le_mul (hv_sub_one t) (hg'_norm t l) (norm_nonneg _) (by positivity))).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_disk_pos.le) hM_F_pos.le).trans <| (by field_simp [hC_glue_pos.ne', hM_F_pos.ne'] : C_disk * (ε_eff / (C_glue * (C_disk + 1) * M_F)) * M_F = (ε_eff / C_glue) * (C_disk / (C_disk + 1))) ▸ mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    · exact (hg'_diff t l).trans <| (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hM_F_pos.le).trans_eq (by field_simp [hC_glue_pos.ne', hM_F_pos.ne'])
  have hF'_span : Ideal.span (Set.range F') = ⊤ := by
    have hlt : ‖1 - ∑ l : κ, w₀ l * F' l‖ < 1 := by
      rw [norm_sub_rev, ← hw₀, ← Finset.sum_sub_distrib]; refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) fun l _ ↦ ?_).trans_lt (by norm_num)
      rw [← mul_sub]; exact ((norm_mul_le _ _).trans (mul_le_mul (by dsimp only [M_w]; linarith [Finset.single_le_sum (f := fun l' ↦ ‖w₀ l'‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)]) ((hF'_diff_eff l).trans (min_le_right _ _)) (norm_nonneg _) hM_w_pos.le)).trans_eq (by field_simp [hM_w_pos.ne'])
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)) (by simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hlt)
  have hπ_inj : ∀ a : B₀, (∀ t : T, (V t).toSections a = 0) → a = 0 := fun a ha ↦ (existsUnique_gluing_of_standardCover hT hT_span V (mem_standardRational hB₀ hT_span) (fun _ ↦ 0) (fun _ _ ↦ by simp)).unique ha (fun _ ↦ map_zero _)
  have hcoords_V (t : T) (j : κ) : L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom (algebraMap (V t).sections (Localization.Away ((V t).toSections (F' j))))) ≫ u'_V t) (fun l ↦ algebraMap (V t).sections (Localization.Away ((V t).toSections (F' j))) ((V t).toSections (F' l))) := by
    have hhom : L.IsHomogeneousCoords (u'_V t) (fun l ↦ (V t).toSections (F' l)) := by
      rw [show (fun l ↦ (V t).toSections (F' l)) = (v t * (u₀_t t : (V t).sections)) • r' t from funext fun l ↦ by simp only [Pi.smul_apply, smul_eq_mul, hF'_eq, g']; ring]
      exact (hL.isLinearSystem.isHomogeneousCoords_transition (hlands' t)).smul ((hv_unit t).mul (u₀_t t).isUnit)
    have hidx_unit : IsUnit ((V t).toSections (F' (idx t))) := by rw [hF'_eq (idx t) t]; dsimp only [g', r']; rw [L.transition_self (idx t) _ _ (hlands' t), mul_one]; exact (hv_unit t).mul (u₀_t t).isUnit
    exact hhom.map hL.isLinearSystem hidx_unit (CommRingCat.ofHom (algebraMap (V t).sections _))
  obtain ⟨φ, ⟨hφ_over, hφ_coords, hφ_res⟩, -⟩ := exists_lift_of_projEmbedding_of_injective_family A L hL B₀ F' hF'_span (fun t : T ↦ (V t).sections)
    (fun t : T ↦ (V t).toSections) hπ_inj u'_V (fun t ↦ by rw [Category.assoc, Over.w (u₀ * D.expPt h)]; dsimp only [Over.mk_hom, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext (V t).toSections.commutes) hcoords_V
  have hφ_eq : φ = u' := eq_of_jointly_injective_spec_hom (fun t : T ↦ (V t).toSections.toRingHom) hπ_inj (hφ_over.trans (Over.w (u₀ * D.expPt h)).symm) hφ_res
  exact ⟨F', hF'_span, fun l ↦ (hF'_diff_eff l).trans (min_le_left _ _), fun B _ ψ ↦ by change L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u') _; rw [← hφ_eq]; exact hφ_coords B ψ⟩

end Main
end Lib.AlgebraicGeometry.Degeneration
