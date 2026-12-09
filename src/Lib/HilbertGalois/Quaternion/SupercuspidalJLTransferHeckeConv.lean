module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeDefs
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Convolution algebra, product compatibility, and local projection idempotency
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

private lemma apply_mk_out {G α : Type*} [Group G] {K : Subgroup G} {φ : G → α}
    (hφ : ∀ u ∈ K, ∀ g, φ (g * u) = φ g) (x : G) : φ (QuotientGroup.mk (s := K) x).out = φ x := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K x; rw [hu, hφ u u.2]
private lemma mk_mul_out_eq {G : Type*} [Group G] (K : Subgroup G) (u : G) (q : G ⧸ K) :
    ∃ k : K, (u • q).out = u * q.out * k.1 := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (u * q.out)
  have hmk : QuotientGroup.mk (s := K) (u * q.out) = u • q := by
    change u • QuotientGroup.mk (s := K) q.out = u • q; rw [QuotientGroup.out_eq']
  exact ⟨k, by simpa [hmk] using hk⟩
private lemma out_not_mem_of_ne_mk_one {G : Type*} [Group G] {K : Subgroup G} {q : G ⧸ K}
    (hq : q ≠ QuotientGroup.mk (1 : G)) : q.out ∉ K := fun h ↦
  hq <| (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr (by simpa using h))
private lemma out_mk_one_mem {G : Type*} [Group G] (K : Subgroup G) :
    (QuotientGroup.mk (s := K) (1 : G)).out ∈ K := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K 1
  rw [show (QuotientGroup.mk (s := K) (1 : G)).out = u.1 by simpa using hu]; exact u.2

lemma isGrpTestFn_grpInd {G : Type*} [Group G] (K : Subgroup G) : IsGrpTestFn K (grpInd K) := by
  refine ⟨fun _ hu _ ↦ by simp [grpInd, K.mul_mem_cancel_left hu],
    fun _ hu _ ↦ by simp [grpInd, K.mul_mem_cancel_right hu],
    (Set.finite_singleton (QuotientGroup.mk (1 : G))).subset fun q hq ↦ ?_⟩
  have hmem : q.out ∈ K := by_contra fun hn ↦ hq (by simp [grpInd, hn])
  exact (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr (by simpa using hmem))
lemma grpConvOp_grpInd {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [T2Space V] (K : Subgroup G) {f : G → V}
    (hf : ∀ u ∈ K, ∀ g, f (g * u) = f g) : grpConvOp K (grpInd K) f = f := by
  ext g; simp only [grpConvOp]
  rw [tsum_eq_single (QuotientGroup.mk (1 : G)) fun q hq ↦ by simp [grpInd, out_not_mem_of_ne_mk_one hq]]
  have h1 := out_mk_one_mem K; simp [grpInd, h1, hf _ h1 g]
lemma grpConv_grpInd_left {G : Type*} [Group G] (K : Subgroup G) {φ : G → ℂ}
    (hφ : IsGrpTestFn K φ) : grpConv K (grpInd K) φ = φ := by
  ext g; simp only [grpConv]
  rw [tsum_eq_single (QuotientGroup.mk (1 : G)) fun q hq ↦ by simp [grpInd, out_not_mem_of_ne_mk_one hq]]
  have h1 := out_mk_one_mem K; simp [grpInd, h1, hφ.1 _ (K.inv_mem h1) g]
lemma grpConv_grpInd_right {G : Type*} [Group G] (K : Subgroup G) {φ : G → ℂ}
    (hφ : IsGrpTestFn K φ) : grpConv K φ (grpInd K) = φ := by
  ext g; simp only [grpConv]
  rw [tsum_eq_single (QuotientGroup.mk g) fun q hq ↦ by
    have hnot : q.out⁻¹ * g ∉ K := fun h ↦ hq <| (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr h)
    simp [grpInd, hnot]]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K g; simp [grpInd, hu, hφ.2.1 u.1 u.2]

lemma isGrpTestFn_grpConv {G : Type*} [Group G] (K : Subgroup G) {φ₁ φ₂ : G → ℂ}
    (h₁ : IsGrpTestFn K φ₁) (h₂ : IsGrpTestFn K φ₂) : IsGrpTestFn K (grpConv K φ₁ φ₂) := by
  refine ⟨fun u hu g ↦ ?_, fun _ hu _ ↦ tsum_congr fun q ↦ by rw [← mul_assoc, h₂.2.1 _ hu], ?_⟩
  · simp only [grpConv]
    refine (Equiv.tsum_eq (MulAction.toPerm (⟨u, hu⟩ : K))
      (fun q : G ⧸ K ↦ φ₁ q.out * φ₂ (q.out⁻¹ * (u * g)))).symm.trans (tsum_congr fun q ↦ ?_)
    obtain ⟨k, hk⟩ := mk_mul_out_eq K u q
    have hout : (MulAction.toPerm (⟨u, hu⟩ : K) q).out = u * q.out * k.1 := hk
    rw [hout, h₁.2.1 k.1 k.2, h₁.1 u hu,
      show (u * q.out * k.1)⁻¹ * (u * g) = k.1⁻¹ * (q.out⁻¹ * g) by group, h₂.1 _ (K.inv_mem k.2)]
  · refine ((h₁.2.2.prod h₂.2.2).image
      (fun p : (G ⧸ K) × (G ⧸ K) ↦ QuotientGroup.mk (p.1.out * p.2.out))).subset fun q hq ↦ ?_
    obtain ⟨r, hr⟩ : ∃ r : G ⧸ K, φ₁ r.out * φ₂ (r.out⁻¹ * q.out) ≠ 0 := by
      by_contra h; push Not at h; exact hq (by simp [grpConv, h])
    obtain ⟨hr1, _⟩ := mul_ne_zero_iff.mp hr
    refine ⟨(r, QuotientGroup.mk (r.out⁻¹ * q.out)), ⟨hr1, ?_⟩, ?_⟩
    · change φ₂ (QuotientGroup.mk (r.out⁻¹ * q.out)).out ≠ 0; rwa [apply_mk_out h₂.2.1]
    · dsimp only; obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K (r.out⁻¹ * q.out)
      rw [hu, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      exact (QuotientGroup.eq.mpr (by simp [u.2])).trans (QuotientGroup.out_eq' q)

lemma grpConvOp_grpConv_eq {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [T2Space V] (K : Subgroup G) {φ₁ φ₂ : G → ℂ}
    (h₁ : IsGrpTestFn K φ₁) (h₂ : IsGrpTestFn K φ₂) {f : G → V}
    (hf : ∀ u ∈ K, ∀ g, f (g * u) = f g) :
    grpConvOp K (grpConv K φ₁ φ₂) f = grpConvOp K φ₁ (grpConvOp K φ₂ f) := by
  ext g; let S₁ := h₁.2.2.toFinset; let S₂ := h₂.2.2.toFinset
  let S₁₂ := (isGrpTestFn_grpConv K h₁ h₂).2.2.toFinset
  let S : Finset (G ⧸ K) := S₁₂ ∪ S₁.biUnion (fun r ↦ S₂.image (fun s ↦ r.out • s))
  change ∑' q : G ⧸ K, grpConv K φ₁ φ₂ q.out • f (g * q.out) =
    ∑' r : G ⧸ K, φ₁ r.out • (∑' s : G ⧸ K, φ₂ s.out • f ((g * r.out) * s.out))
  rw [tsum_eq_sum (s := S) fun q hq ↦ by simp [show grpConv K φ₁ φ₂ q.out = 0 by
        simpa [S₁₂, Set.Finite.mem_toFinset] using fun h ↦ hq (Finset.subset_union_left h)],
    tsum_eq_sum (s := S₁) fun r hr ↦ by simp [show φ₁ r.out = 0 by simpa [S₁, Set.Finite.mem_toFinset] using hr]]
  simp_rw [show ∀ x, grpConv K φ₁ φ₂ x = ∑ r ∈ S₁, φ₁ r.out * φ₂ (r.out⁻¹ * x) from fun x ↦
    tsum_eq_sum fun r hr ↦ by simp [show φ₁ r.out = 0 by simpa [S₁, Set.Finite.mem_toFinset] using hr],
    Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hq_tsum : ∑ q ∈ S, (φ₁ r.out * φ₂ (r.out⁻¹ * q.out)) • f (g * q.out) =
      ∑' q : G ⧸ K, (φ₁ r.out * φ₂ (r.out⁻¹ * q.out)) • f (g * q.out) := (tsum_eq_sum fun q hq ↦ by
    have hs_not : r.out⁻¹ • q ∉ S₂ := fun hs ↦ hq <| Finset.mem_union_right _ <|
      Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨r.out⁻¹ • q, hs, smul_inv_smul _ _⟩⟩
    obtain ⟨k, hk⟩ := mk_mul_out_eq K r.out⁻¹ q
    have h0' : φ₂ (r.out⁻¹ • q).out = 0 := by simpa [S₂, Set.Finite.mem_toFinset] using hs_not
    simp [show φ₂ (r.out⁻¹ * q.out) = 0 by rwa [hk, h₂.2.1 k.1 k.2] at h0']).symm
  rw [hq_tsum, ← Equiv.tsum_eq (MulAction.toPerm r.out)]
  rw [show (∑' s : G ⧸ K, (φ₁ r.out * φ₂ (r.out⁻¹ * (MulAction.toPerm r.out s).out)) •
      f (g * (MulAction.toPerm r.out s).out)) =
      ∑' s : G ⧸ K, φ₁ r.out • (φ₂ s.out • f ((g * r.out) * s.out)) from tsum_congr fun s ↦ by
    obtain ⟨k, hk⟩ := mk_mul_out_eq K r.out s
    have hout : (MulAction.toPerm r.out s).out = r.out * s.out * k.1 := hk
    rw [hout, show r.out⁻¹ * (r.out * s.out * k.1) = s.out * k.1 by group,
      h₂.2.1 k.1 k.2, show g * (r.out * s.out * k.1) = (g * r.out * s.out) * k.1 by group, hf k.1 k.2, smul_smul],
    tsum_eq_sum (s := S₂) fun s hs ↦ by simp [show φ₂ s.out = 0 by simpa [S₂, Set.Finite.mem_toFinset] using hs],
    tsum_eq_sum (s := S₂) fun s hs ↦ by simp [show φ₂ s.out = 0 by simpa [S₂, Set.Finite.mem_toFinset] using hs], Finset.smul_sum]

lemma grpConv_assoc {G : Type*} [Group G] (K : Subgroup G) {φ₁ φ₂ φ₃ : G → ℂ}
    (h₁ : IsGrpTestFn K φ₁) (h₂ : IsGrpTestFn K φ₂) (h₃ : IsGrpTestFn K φ₃) :
    grpConv K (grpConv K φ₁ φ₂) φ₃ = grpConv K φ₁ (grpConv K φ₂ φ₃) := by
  ext g
  have hf : ∀ u ∈ K, ∀ x, φ₃ (x * u)⁻¹ = φ₃ x⁻¹ := fun u hu x ↦ by rw [_root_.mul_inv_rev, h₃.1 u⁻¹ (K.inv_mem hu)]
  simpa [grpConvOp, grpConv, smul_eq_mul, _root_.mul_inv_rev] using
    congrFun (grpConvOp_grpConv_eq K h₁ h₂ (f := fun x : G ↦ φ₃ x⁻¹) hf) g⁻¹

private def quotProdEquiv {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂]
    (e : G ≃* G₁ × G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) :
    G ⧸ (K₁.prod K₂).comap e.toMonoidHom ≃ (G₁ ⧸ K₁) × (G₂ ⧸ K₂) where
  toFun q := Quotient.liftOn' q (fun g ↦ (QuotientGroup.mk (e g).1, QuotientGroup.mk (e g).2)) fun _ _ h ↦ by
    obtain ⟨h1, h2⟩ := QuotientGroup.leftRel_apply.mp h
    exact Prod.ext (QuotientGroup.eq.mpr (by simpa using h1)) (QuotientGroup.eq.mpr (by simpa using h2))
  invFun p := Quotient.liftOn₂' p.1 p.2 (fun x₁ x₂ ↦ QuotientGroup.mk (e.symm (x₁, x₂))) fun _ _ _ _ h1 h2 ↦
    QuotientGroup.eq.mpr ⟨by simpa [map_mul, map_inv] using QuotientGroup.leftRel_apply.mp h1,
      by simpa [map_mul, map_inv] using QuotientGroup.leftRel_apply.mp h2⟩
  left_inv q := by induction q using Quotient.inductionOn' with | h g =>
    change QuotientGroup.mk (e.symm ((e g).1, (e g).2)) = QuotientGroup.mk g; simp
  right_inv p := by rcases p with ⟨q₁, q₂⟩; induction q₁ using Quotient.inductionOn' with | h x₁ =>
    induction q₂ using Quotient.inductionOn' with | h x₂ =>
    change (QuotientGroup.mk (e (e.symm (x₁, x₂))).1, QuotientGroup.mk (e (e.symm (x₁, x₂))).2) =
      (QuotientGroup.mk x₁, QuotientGroup.mk x₂); simp

private lemma quotProdEquiv_mk {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂]
    (e : G ≃* G₁ × G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (g : G) :
    quotProdEquiv e K₁ K₂ (QuotientGroup.mk g) = (QuotientGroup.mk (e g).1, QuotientGroup.mk (e g).2) :=
  rfl

private lemma grpProdFn_quot_out {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂]
    (e : G ≃* G₁ × G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) {φ₁ : G₁ → ℂ} {φ₂ : G₂ → ℂ}
    (h₁ : ∀ u ∈ K₁, ∀ x, φ₁ (x * u) = φ₁ x) (h₂ : ∀ u ∈ K₂, ∀ x, φ₂ (x * u) = φ₂ x)
    (q : G ⧸ (K₁.prod K₂).comap e.toMonoidHom) :
    grpProdFn e φ₁ φ₂ q.out = φ₁ (quotProdEquiv e K₁ K₂ q).1.out * φ₂ (quotProdEquiv e K₁ K₂ q).2.out := by
  have hq : quotProdEquiv e K₁ K₂ q = (QuotientGroup.mk (e q.out).1, QuotientGroup.mk (e q.out).2) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q, quotProdEquiv_mk]
  rw [congrArg Prod.fst hq, congrArg Prod.snd hq, apply_mk_out h₁, apply_mk_out h₂]; rfl

lemma isGrpTestFn_grpProdFn {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂]
    (e : G ≃* G₁ × G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) {φ₁ : G₁ → ℂ} {φ₂ : G₂ → ℂ}
    (h₁ : IsGrpTestFn K₁ φ₁) (h₂ : IsGrpTestFn K₂ φ₂) :
    IsGrpTestFn ((K₁.prod K₂).comap e.toMonoidHom) (grpProdFn e φ₁ φ₂) := by
  refine ⟨fun u hu g ↦ ?_, fun u hu g ↦ ?_, Set.Finite.of_finite_image (f := quotProdEquiv e K₁ K₂)
    ((h₁.2.2.prod h₂.2.2).subset ?_) (quotProdEquiv e K₁ K₂).injective.injOn⟩
  · simp only [grpProdFn, map_mul, Prod.fst_mul, Prod.snd_mul]; rw [h₁.1 _ (by simpa using hu.1), h₂.1 _ (by simpa using hu.2)]
  · simp only [grpProdFn, map_mul, Prod.fst_mul, Prod.snd_mul]; rw [h₁.2.1 _ (by simpa using hu.1), h₂.2.1 _ (by simpa using hu.2)]
  · rintro _ ⟨q, hq, rfl⟩; simp only [Set.mem_ofPred_eq] at hq
    rw [grpProdFn_quot_out e K₁ K₂ h₁.2.1 h₂.2.1] at hq; exact mul_ne_zero_iff.mp hq

lemma isGrpTestFn_grpProdFn_iff {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂]
    (e : G ≃* G₁ × G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) {φ₁ : G₁ → ℂ} {φ₂ : G₂ → ℂ}
    (hne₁ : ∃ x₁, φ₁ x₁ ≠ 0) (hne₂ : ∃ x₂, φ₂ x₂ ≠ 0) :
    IsGrpTestFn ((K₁.prod K₂).comap e.toMonoidHom) (grpProdFn e φ₁ φ₂) ↔
      IsGrpTestFn K₁ φ₁ ∧ IsGrpTestFn K₂ φ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ isGrpTestFn_grpProdFn e K₁ K₂ h₁ h₂⟩
  obtain ⟨x₁, hx₁⟩ := hne₁; obtain ⟨x₂, hx₂⟩ := hne₂
  have h1 : ∀ u ∈ K₁, ∀ y, φ₁ (u * y) = φ₁ y ∧ φ₁ (y * u) = φ₁ y := fun u hu y ↦
    ⟨mul_right_cancel₀ hx₂ <| by simpa [grpProdFn, e.apply_symm_apply] using h.1 (e.symm (u, 1)) ⟨by simpa using hu, by simp [K₂.one_mem]⟩ (e.symm (y, x₂)),
     mul_right_cancel₀ hx₂ <| by simpa [grpProdFn, e.apply_symm_apply] using h.2.1 (e.symm (u, 1)) ⟨by simpa using hu, by simp [K₂.one_mem]⟩ (e.symm (y, x₂))⟩
  have h2 : ∀ u ∈ K₂, ∀ y, φ₂ (u * y) = φ₂ y ∧ φ₂ (y * u) = φ₂ y := fun u hu y ↦
    ⟨mul_left_cancel₀ hx₁ <| by simpa [grpProdFn, e.apply_symm_apply] using h.1 (e.symm (1, u)) ⟨by simp [K₁.one_mem], by simpa using hu⟩ (e.symm (x₁, y)),
     mul_left_cancel₀ hx₁ <| by simpa [grpProdFn, e.apply_symm_apply] using h.2.1 (e.symm (1, u)) ⟨by simp [K₁.one_mem], by simpa using hu⟩ (e.symm (x₁, y))⟩
  have hprod := h.2.2.image (quotProdEquiv e K₁ K₂)
  refine ⟨⟨fun u hu y ↦ (h1 u hu y).1, fun u hu y ↦ (h1 u hu y).2, (hprod.image Prod.fst).subset fun q₁ hq₁ ↦
    ⟨(q₁, QuotientGroup.mk x₂), ⟨(quotProdEquiv e K₁ K₂).symm (q₁, QuotientGroup.mk x₂), ?_, (quotProdEquiv e K₁ K₂).apply_symm_apply _⟩, rfl⟩⟩,
    ⟨fun u hu y ↦ (h2 u hu y).1, fun u hu y ↦ (h2 u hu y).2, (hprod.image Prod.snd).subset fun q₂ hq₂ ↦
    ⟨(QuotientGroup.mk x₁, q₂), ⟨(quotProdEquiv e K₁ K₂).symm (QuotientGroup.mk x₁, q₂), ?_, (quotProdEquiv e K₁ K₂).apply_symm_apply _⟩, rfl⟩⟩⟩
  · change grpProdFn e φ₁ φ₂ ((quotProdEquiv e K₁ K₂).symm (q₁, QuotientGroup.mk x₂)).out ≠ 0
    rw [grpProdFn_quot_out e K₁ K₂ (fun u hu y ↦ (h1 u hu y).2) (fun u hu y ↦ (h2 u hu y).2), (quotProdEquiv e K₁ K₂).apply_symm_apply]
    simpa [apply_mk_out (fun u hu y ↦ (h2 u hu y).2)] using mul_ne_zero hq₁ hx₂
  · change grpProdFn e φ₁ φ₂ ((quotProdEquiv e K₁ K₂).symm (QuotientGroup.mk x₁, q₂)).out ≠ 0
    rw [grpProdFn_quot_out e K₁ K₂ (fun u hu y ↦ (h1 u hu y).2) (fun u hu y ↦ (h2 u hu y).2), (quotProdEquiv e K₁ K₂).apply_symm_apply]
    simpa [apply_mk_out (fun u hu y ↦ (h1 u hu y).2)] using mul_ne_zero hx₁ hq₂

lemma grpConv_grpProdFn {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂]
    (e : G ≃* G₁ × G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) {φ₁ ψ₁ : G₁ → ℂ} {φ₂ ψ₂ : G₂ → ℂ}
    (hφ₁ : IsGrpTestFn K₁ φ₁) (hψ₁ : IsGrpTestFn K₁ ψ₁) (hφ₂ : IsGrpTestFn K₂ φ₂) (hψ₂ : IsGrpTestFn K₂ ψ₂) :
    grpConv ((K₁.prod K₂).comap e.toMonoidHom) (grpProdFn e φ₁ φ₂) (grpProdFn e ψ₁ ψ₂) =
      grpProdFn e (grpConv K₁ φ₁ ψ₁) (grpConv K₂ φ₂ ψ₂) := by
  ext g; simp only [grpConv, grpProdFn]
  have hterm (q : G ⧸ (K₁.prod K₂).comap e.toMonoidHom) :
      (φ₁ (e q.out).1 * φ₂ (e q.out).2) * (ψ₁ (e (q.out⁻¹ * g)).1 * ψ₂ (e (q.out⁻¹ * g)).2) =
        (φ₁ (quotProdEquiv e K₁ K₂ q).1.out * ψ₁ ((quotProdEquiv e K₁ K₂ q).1.out⁻¹ * (e g).1)) *
          (φ₂ (quotProdEquiv e K₁ K₂ q).2.out * ψ₂ ((quotProdEquiv e K₁ K₂ q).2.out⁻¹ * (e g).2)) := by
    have hq : quotProdEquiv e K₁ K₂ q = (QuotientGroup.mk (e q.out).1, QuotientGroup.mk (e q.out).2) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q, quotProdEquiv_mk]
    obtain ⟨u₁, hu₁⟩ := QuotientGroup.mk_out_eq_mul K₁ (e q.out).1; obtain ⟨u₂, hu₂⟩ := QuotientGroup.mk_out_eq_mul K₂ (e q.out).2
    have h1 : (quotProdEquiv e K₁ K₂ q).1.out = (e q.out).1 * u₁.1 := (congrArg Prod.fst hq) ▸ hu₁
    have h2 : (quotProdEquiv e K₁ K₂ q).2.out = (e q.out).2 * u₂.1 := (congrArg Prod.snd hq) ▸ hu₂
    simp only [map_mul, map_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, h1, h2,
      hφ₁.2.1 u₁.1 u₁.2, hφ₂.2.1 u₂.1 u₂.2, _root_.mul_inv_rev, mul_assoc, hψ₁.1 _ (K₁.inv_mem u₁.2), hψ₂.1 _ (K₂.inv_mem u₂.2)]; ring
  simp_rw [hterm]; rw [← Equiv.tsum_eq (quotProdEquiv e K₁ K₂).symm]; simp only [Equiv.apply_symm_apply]
  let S₁ := hφ₁.2.2.toFinset; let S₂ := hφ₂.2.2.toFinset
  rw [tsum_eq_sum (s := S₁ ×ˢ S₂) fun p hp ↦ (by
      rcases not_and_or.mp (Finset.mem_product.not.mp hp) with h | h
      · simp [show φ₁ p.1.out = 0 by simpa [S₁, Set.Finite.mem_toFinset] using h]
      · simp [show φ₂ p.2.out = 0 by simpa [S₂, Set.Finite.mem_toFinset] using h]),
    tsum_eq_sum (s := S₁) fun q₁ hq₁ ↦ by simp [show φ₁ q₁.out = 0 by simpa [S₁, Set.Finite.mem_toFinset] using hq₁],
    tsum_eq_sum (s := S₂) fun q₂ hq₂ ↦ by simp [show φ₂ q₂.out = 0 by simpa [S₂, Set.Finite.mem_toFinset] using hq₂],
    Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
section GlobalQuat
variable {F : Type} [Field F] [NumberField F]
private def defProdEquiv (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀)) :
    D_inf.QuatAdelic ≃* quatAwaySubgroup D_inf v₀ × GL (Fin 2) (New.LocField v₀) :=
  (quatProductEquiv D_inf v₀).trans (MulEquiv.prodCongr (MulEquiv.refl _)
    { toEquiv := ⟨fun x ↦ Units.map φ_v₀.toMonoidHom x, fun y ↦ Units.map φ_v₀.symm.toMonoidHom y,
        fun x ↦ Units.ext (φ_v₀.symm_apply_apply x.1), fun y ↦ Units.ext (φ_v₀.apply_symm_apply y.1)⟩,
      map_mul' := map_mul (Units.map φ_v₀.toMonoidHom) })
private lemma isGrpTestFn_of_finite_quot {G : Type*} [Group G] (K H : Subgroup G)
    [Finite (K ⧸ H.subgroupOf K)] {f : G → ℂ} (hsupp : ∀ x, f x ≠ 0 → x ∈ K)
    (hbi : ∀ u ∈ H, ∀ x, f (u * x) = f x ∧ f (x * u) = f x) : IsGrpTestFn H f := by
  refine ⟨fun u hu x ↦ (hbi u hu x).1, fun u hu x ↦ (hbi u hu x).2, Set.finite_coe_iff.mp <|
    Finite.of_injective (fun q : {q : G ⧸ H | f q.out ≠ 0} ↦
      (QuotientGroup.mk ⟨q.1.out, hsupp _ q.2⟩ : K ⧸ H.subgroupOf K)) fun q₁ q₂ h ↦ Subtype.ext ?_⟩
  have h'' := QuotientGroup.eq.mp h; have h' : q₁.1.out⁻¹ * q₂.1.out ∈ H := h''
  exact (QuotientGroup.out_eq' q₁.1).symm.trans ((QuotientGroup.eq.mpr h').trans (QuotientGroup.out_eq' q₂.1))
lemma isGrpTestFn_of_localIntGL (v₀ : New.FinPlace F) (m : ℕ) {f_v₀ : GL (Fin 2) (New.LocField v₀) → ℂ}
    (hsupp : ∀ x, f_v₀ x ≠ 0 → x ∈ New.localIntGL (Fin 2) v₀)
    (hbi : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ x, f_v₀ (u * x) = f_v₀ x ∧ f_v₀ (x * u) = f_v₀ x) :
    IsGrpTestFn (New.localCongruence (Fin 2) v₀ m) f_v₀ :=
  have _ := finite_localIntGL_quot_localCongruence v₀ m; isGrpTestFn_of_finite_quot _ _ hsupp hbi
lemma isGrpTestFn_of_divOrderUnits (D_v₀ : QuatAlg F) (𝒪₀ : D_v₀.QuatOrder) (v₀ : New.FinPlace F) (m : ℕ)
    {f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ} (hsupp : ∀ x, f_Div x ≠ 0 → x ∈ divOrderUnits D_v₀ 𝒪₀ v₀)
    (hbi : ∀ u ∈ divCongruence D_v₀ 𝒪₀ v₀ m, ∀ x, f_Div (u * x) = f_Div x ∧ f_Div (x * u) = f_Div x) :
    IsGrpTestFn (divCongruence D_v₀ 𝒪₀ v₀ m) f_Div :=
  have _ := (isOpen_and_isCompact_divCongruence D_v₀ 𝒪₀ v₀ m).2.2; isGrpTestFn_of_finite_quot _ _ hsupp hbi
lemma localProjTestFn_eq_defTestFn (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ φ_v₀) (c_idemp : ℂ) {f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ}
    (hf_supp : ∀ g, f_GL2 g ≠ 0 → g ∈ New.localIntGL (Fin 2) v₀) :
    localProjTestFn D_inf v₀ φ_v₀ K' c_idemp f_GL2 =
      defTestFn D_inf v₀ φ_v₀ (grpInd (K_away_inf D_inf v₀ K₀)) (c_idemp • f_GL2) := by
  ext g; have hmem := mem_K'_iff_product D_inf v₀ φ_v₀ K' K₀ hK₀_le hK'_away hmax_v₀ g
  dsimp only [localProjTestFn, defTestFn, grpInd, Pi.smul_apply, smul_eq_mul]
  by_cases hg : g ∈ K'
  · simp [hg, (hmem.mp hg).1]
  · simp only [hg, ↓reduceIte]
    by_cases h1 : (quatProductEquiv D_inf v₀ g).1 ∈ K_away_inf D_inf v₀ K₀
    · have hf0 : f_GL2 (Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ g)) = 0 :=
        by_contra fun hne ↦ hg (hmem.mpr ⟨h1, hf_supp _ hne⟩)
      simp only [h1, ↓reduceIte, hf0, mul_zero]
    · simp [h1]
lemma grpConv_localCongruence_idemp [NumberField.IsTotallyReal F] (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (v₀ : New.FinPlace F) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D.atFinPlace v₀)ˣ → ℂ)
    (hpair : IsLocalSupercuspidalPair D 𝒪 v₀ ω m c_idemp f_GL2 f_Div) :
    grpConv (New.localCongruence (Fin 2) v₀ m) (c_idemp • f_GL2) (c_idemp • f_GL2) = c_idemp • f_GL2 := by
  let K₁ := New.localIntGL (Fin 2) v₀; let H := New.localCongruence (Fin 2) v₀ m
  have _ := finite_localIntGL_quot_localCongruence v₀ m; have : Fintype (K₁ ⧸ H.subgroupOf K₁) := Fintype.ofFinite _
  let ι : K₁ ⧸ H.subgroupOf K₁ → GL (Fin 2) (New.LocField v₀) ⧸ H := fun r ↦
    Quotient.liftOn' r (fun x ↦ QuotientGroup.mk x.1)
      fun _ _ h ↦ QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := H.subgroupOf K₁)).mp h)
  have hι (x : K₁) : ι (QuotientGroup.mk x) = QuotientGroup.mk x.1 := by dsimp [ι]
  have hinj : Function.Injective ι := fun a b h ↦ by
    induction a using Quotient.inductionOn' with | h x => induction b using Quotient.inductionOn' with | h y =>
    rw [hι, hι] at h; have h' := QuotientGroup.eq.mp h; exact QuotientGroup.eq.mpr h'
  ext g; simp only [grpConv, Pi.smul_apply, smul_eq_mul]
  rw [tsum_eq_sum (s := Finset.univ.image ι) fun q hq ↦ by
      have hnot : q.out ∉ K₁ := fun hmem ↦ hq <| Finset.mem_image.mpr
        ⟨QuotientGroup.mk ⟨q.out, hmem⟩, Finset.mem_univ _, by rw [hι]; exact QuotientGroup.out_eq' q⟩
      simp [show f_GL2 q.out = 0 by by_contra hne; exact hnot (hpair.supp_gl2 _ hne)],
    Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  have hterm (r : K₁ ⧸ H.subgroupOf K₁) :
      c_idemp * f_GL2 (ι r).out * (c_idemp * f_GL2 ((ι r).out⁻¹ * g)) =
        c_idemp * (c_idemp * (f_GL2 r.out.1 * f_GL2 (r.out.1⁻¹ * g))) := by
    have hmk : ι r = QuotientGroup.mk r.out.1 := by conv_lhs => rw [← QuotientGroup.out_eq' r, hι]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H r.out.1
    have hout : (ι r).out = r.out.1 * u.1 := hmk ▸ hu
    rw [hout, (hpair.biinv_gl2 u.1 u.2 _).2, _root_.mul_inv_rev, mul_assoc u.1⁻¹ _ g,
      (hpair.biinv_gl2 u.1⁻¹ (H.inv_mem u.2) _).1]; ring
  simp_rw [hterm]; rw [← Finset.mul_sum, ← Finset.mul_sum, ← tsum_fintype (L := .unconditional _), hpair.idemp_gl2 g]
section DefConv
variable (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
  (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
  (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
  (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
  (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
  (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ φ_v₀)
include D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
private lemma K₀_eq_comap_defProd :
    K₀ = ((K_away_inf D_inf v₀ K₀).prod (New.localCongruence (Fin 2) v₀ m)).comap
      (defProdEquiv D_inf v₀ φ_v₀).toMonoidHom :=
  Subgroup.ext fun g ↦ (mem_K₀_iff_product D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ g).trans Iff.rfl
lemma isGrpTestFn_defTestFn_iff {φ_away : quatAwaySubgroup D_inf v₀ → ℂ} {f_v₀ : GL (Fin 2) (New.LocField v₀) → ℂ}
    (hne₁ : ∃ x, φ_away x ≠ 0) (hne₂ : ∃ x, f_v₀ x ≠ 0) :
    IsGrpTestFn K₀ (defTestFn D_inf v₀ φ_v₀ φ_away f_v₀) ↔
      IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ_away ∧ IsGrpTestFn (New.localCongruence (Fin 2) v₀ m) f_v₀ := by
  have hdef : defTestFn D_inf v₀ φ_v₀ φ_away f_v₀ = grpProdFn (defProdEquiv D_inf v₀ φ_v₀) φ_away f_v₀ := rfl
  have h := isGrpTestFn_grpProdFn_iff (defProdEquiv D_inf v₀ φ_v₀) (K_away_inf D_inf v₀ K₀) (New.localCongruence (Fin 2) v₀ m) hne₁ hne₂
  rw [hdef]; rwa [← K₀_eq_comap_defProd D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀] at h
lemma grpConv_defTestFn {φ₁ φ₂ : quatAwaySubgroup D_inf v₀ → ℂ} {f₁ f₂ : GL (Fin 2) (New.LocField v₀) → ℂ}
    (hφ₁ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ₁) (hφ₂ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ₂)
    (hf₁ : IsGrpTestFn (New.localCongruence (Fin 2) v₀ m) f₁) (hf₂ : IsGrpTestFn (New.localCongruence (Fin 2) v₀ m) f₂) :
    grpConv K₀ (defTestFn D_inf v₀ φ_v₀ φ₁ f₁) (defTestFn D_inf v₀ φ_v₀ φ₂ f₂) =
      defTestFn D_inf v₀ φ_v₀ (grpConv (K_away_inf D_inf v₀ K₀) φ₁ φ₂) (grpConv (New.localCongruence (Fin 2) v₀ m) f₁ f₂) := by
  have hdef (φ) (g) : defTestFn D_inf v₀ φ_v₀ φ g = grpProdFn (defProdEquiv D_inf v₀ φ_v₀) φ g := rfl
  have h := grpConv_grpProdFn (defProdEquiv D_inf v₀ φ_v₀) (K_away_inf D_inf v₀ K₀) (New.localCongruence (Fin 2) v₀ m) hφ₁ hφ₂ hf₁ hf₂
  rw [hdef, hdef, hdef]; rwa [← K₀_eq_comap_defProd D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀] at h
lemma quatConvOp_defTestFn_grpConv [NumberField.IsTotallyReal F] (w : QuatWeight F)
    {φ₁ φ₂ : quatAwaySubgroup D_inf v₀ → ℂ} {f₁ f₂ : GL (Fin 2) (New.LocField v₀) → ℂ}
    (hφ₁ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ₁) (hφ₂ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ₂)
    (hf₁ : IsGrpTestFn (New.localCongruence (Fin 2) v₀ m) f₁) (hf₂ : IsGrpTestFn (New.localCongruence (Fin 2) v₀ m) f₂)
    {f : DefiniteQuatFn D_inf w} (hf : ∀ u ∈ K₀, ∀ g, f (g * u) = f g) :
    quatConvOp D_inf w K₀ (defTestFn D_inf v₀ φ_v₀ φ₁ f₁) (quatConvOp D_inf w K₀ (defTestFn D_inf v₀ φ_v₀ φ₂ f₂) f) =
      quatConvOp D_inf w K₀ (defTestFn D_inf v₀ φ_v₀ (grpConv (K_away_inf D_inf v₀ K₀) φ₁ φ₂)
        (grpConv (New.localCongruence (Fin 2) v₀ m) f₁ f₂)) f := by
  have hK := K₀_eq_comap_defProd D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
  have h1 : IsGrpTestFn K₀ (defTestFn D_inf v₀ φ_v₀ φ₁ f₁) := by
    have h := isGrpTestFn_grpProdFn (defProdEquiv D_inf v₀ φ_v₀) (K_away_inf D_inf v₀ K₀) (New.localCongruence (Fin 2) v₀ m) hφ₁ hf₁; rwa [← hK] at h
  have h2 : IsGrpTestFn K₀ (defTestFn D_inf v₀ φ_v₀ φ₂ f₂) := by
    have h := isGrpTestFn_grpProdFn (defProdEquiv D_inf v₀ φ_v₀) (K_away_inf D_inf v₀ K₀) (New.localCongruence (Fin 2) v₀ m) hφ₂ hf₂; rwa [← hK] at h
  change grpConvOp K₀ _ (grpConvOp K₀ _ f) = grpConvOp K₀ _ f
  rw [← grpConvOp_grpConv_eq K₀ h1 h2 hf, grpConv_defTestFn D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ hφ₁ hφ₂ hf₁ hf₂]
lemma quatConvOp_localProjTestFn_idemp [NumberField.IsTotallyReal F] (𝒪 : D_inf.QuatOrder) (w : QuatWeight F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (f_Div : (D_inf.atFinPlace v₀)ˣ → ℂ) (hpair : IsLocalSupercuspidalPair D_inf 𝒪 v₀ ω m c_idemp f_GL2 f_Div)
    {f : DefiniteQuatFn D_inf w} (hf : f ∈ DefiniteQuatForms D_inf w K₀) :
    quatConvOp D_inf w K₀ (localProjTestFn D_inf v₀ φ_v₀ K' c_idemp f_GL2)
        (quatConvOp D_inf w K₀ (localProjTestFn D_inf v₀ φ_v₀ K' c_idemp f_GL2) f) =
      quatConvOp D_inf w K₀ (localProjTestFn D_inf v₀ φ_v₀ K' c_idemp f_GL2) f := by
  rw [localProjTestFn_eq_defTestFn D_inf v₀ φ_v₀ K' K₀ hK₀_le hK'_away hmax_v₀ c_idemp hpair.supp_gl2]
  have hind := isGrpTestFn_grpInd (K_away_inf D_inf v₀ K₀)
  have hf_gl := isGrpTestFn_of_localIntGL v₀ m (f_v₀ := c_idemp • f_GL2)
    (fun g hg ↦ hpair.supp_gl2 g fun h0 ↦ hg (by simp [h0]))
    fun u hu x ↦ ⟨by change c_idemp * f_GL2 (u * x) = c_idemp * f_GL2 x; rw [(hpair.biinv_gl2 u hu x).1],
      by change c_idemp * f_GL2 (x * u) = c_idemp * f_GL2 x; rw [(hpair.biinv_gl2 u hu x).2]⟩
  rw [quatConvOp_defTestFn_grpConv D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ w hind hind hf_gl hf_gl hf.2.2,
    grpConv_grpInd_left _ hind, grpConv_localCongruence_idemp D_inf 𝒪 v₀ ω m c_idemp f_GL2 f_Div hpair]
end DefConv

section IndefConv
variable {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
  {φ_inf : ∀ p : New.FinPlace F, D_inf.atFinPlace p ≃ₐ[New.LocField p] Matrix (Fin 2) (Fin 2) (New.LocField p)}
  {φ_indef : ∀ p : New.FinPlace F, p ≠ v₀ → D_v₀.atFinPlace p ≃ₐ[New.LocField p] Matrix (Fin 2) (Fin 2) (New.LocField p)}
  {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic} (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
include iso
private def indefProdEquiv : D_v₀.QuatAdelic ≃* quatAwaySubgroup D_inf v₀ × (D_v₀.atFinPlace v₀)ˣ :=
  (quatProductEquiv D_v₀ v₀).trans (MulEquiv.prodCongr iso.toMulEquiv.symm (MulEquiv.refl _))
variable (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
include 𝒪₀ m
private lemma indefLevelSubgroup_eq_comap :
    indefLevelSubgroup iso 𝒪₀ m =
      ((K_away_inf D_inf v₀ K₀).prod (divCongruence D_v₀ 𝒪₀ v₀ m)).comap (indefProdEquiv iso).toMonoidHom :=
  Subgroup.ext fun g ↦ and_congr
    ⟨fun ⟨y, hy, hyx⟩ ↦ by change iso.toMulEquiv y = (quatProductEquiv D_v₀ v₀ g).1 at hyx; change iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ g).1 ∈ _; rw [← hyx, iso.toMulEquiv.symm_apply_apply]; exact hy,
     fun hx ↦ ⟨iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ g).1, hx, iso.toMulEquiv.apply_symm_apply _⟩⟩ Iff.rfl
lemma grpConv_indefTestFn {φ₁ φ₂ : quatAwaySubgroup D_inf v₀ → ℂ} {f₁ f₂ : (D_v₀.atFinPlace v₀)ˣ → ℂ}
    (hφ₁ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ₁) (hφ₂ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ₂)
    (hf₁ : IsGrpTestFn (divCongruence D_v₀ 𝒪₀ v₀ m) f₁) (hf₂ : IsGrpTestFn (divCongruence D_v₀ 𝒪₀ v₀ m) f₂) :
    grpConv (indefLevelSubgroup iso 𝒪₀ m) (indefTestFn iso φ₁ f₁) (indefTestFn iso φ₂ f₂) =
      indefTestFn iso (grpConv (K_away_inf D_inf v₀ K₀) φ₁ φ₂) (grpConv (divCongruence D_v₀ 𝒪₀ v₀ m) f₁ f₂) := by
  have hdef (φ) (f) : indefTestFn iso φ f = grpProdFn (indefProdEquiv iso) φ f := rfl
  have h := grpConv_grpProdFn (indefProdEquiv iso) (K_away_inf D_inf v₀ K₀) (divCongruence D_v₀ 𝒪₀ v₀ m) hφ₁ hφ₂ hf₁ hf₂
  rw [hdef, hdef, hdef]; rwa [← indefLevelSubgroup_eq_comap iso 𝒪₀ m] at h
lemma indefConvOp_indefTestFn_grpConv [NumberField.IsTotallyReal F] (τ₀ : InfinitePlace F) (w : QuatWeight F)
    {φ₁ φ₂ : quatAwaySubgroup D_inf v₀ → ℂ} {f₁ f₂ : (D_v₀.atFinPlace v₀)ˣ → ℂ}
    (hφ₁ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ₁) (hφ₂ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ₂)
    (hf₁ : IsGrpTestFn (divCongruence D_v₀ 𝒪₀ v₀ m) f₁) (hf₂ : IsGrpTestFn (divCongruence D_v₀ 𝒪₀ v₀ m) f₂)
    {f : IndefQuatFn D_v₀ τ₀ w} (hf : ∀ u ∈ indefLevelSubgroup iso 𝒪₀ m, ∀ z g, f z (g * u) = f z g) :
    indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m) (indefTestFn iso φ₁ f₁)
        (indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m) (indefTestFn iso φ₂ f₂) f) =
      indefConvOp D_v₀ τ₀ w (indefLevelSubgroup iso 𝒪₀ m)
        (indefTestFn iso (grpConv (K_away_inf D_inf v₀ K₀) φ₁ φ₂) (grpConv (divCongruence D_v₀ 𝒪₀ v₀ m) f₁ f₂)) f := by
  have hK := indefLevelSubgroup_eq_comap iso 𝒪₀ m
  have h1 : IsGrpTestFn (indefLevelSubgroup iso 𝒪₀ m) (indefTestFn iso φ₁ f₁) := by
    have h := isGrpTestFn_grpProdFn (indefProdEquiv iso) (K_away_inf D_inf v₀ K₀) (divCongruence D_v₀ 𝒪₀ v₀ m) hφ₁ hf₁; rwa [← hK] at h
  have h2 : IsGrpTestFn (indefLevelSubgroup iso 𝒪₀ m) (indefTestFn iso φ₂ f₂) := by
    have h := isGrpTestFn_grpProdFn (indefProdEquiv iso) (K_away_inf D_inf v₀ K₀) (divCongruence D_v₀ 𝒪₀ v₀ m) hφ₂ hf₂; rwa [← hK] at h
  funext z; change grpConvOp (indefLevelSubgroup iso 𝒪₀ m) _ (grpConvOp _ _ (f z)) = grpConvOp _ _ (f z)
  rw [← grpConvOp_grpConv_eq (indefLevelSubgroup iso 𝒪₀ m) h1 h2 (fun u hu g ↦ hf u hu z g), grpConv_indefTestFn iso 𝒪₀ m hφ₁ hφ₂ hf₁ hf₂]
end IndefConv
end GlobalQuat
end Lib.HilbertGalois.SJL
