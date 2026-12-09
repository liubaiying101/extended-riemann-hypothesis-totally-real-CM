module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
import Lib.HilbertGalois.Quaternion.IndefOrbitalMatch
import Lib.HilbertGalois.Quaternion.OrbitalConjugacyBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma centralizer_index_eq_indef (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F)
    (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) {δ : D.Carrierˣ} {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))
    (hnrd : D.nrd δ.val = (γ.det : F)) :
    Finite (gl2ProjCentralizer 𝔫 γ ⧸ (elemCentralizer γ).subgroupOf (gl2ProjCentralizer 𝔫 γ)) ∧
      Finite (quatProjCentralizer D (D.K1Quat e 𝔫) δ ⧸
        (elemCentralizer δ).subgroupOf (quatProjCentralizer D (D.K1Quat e 𝔫) δ)) ∧
      Nat.card (gl2ProjCentralizer 𝔫 γ ⧸ (elemCentralizer γ).subgroupOf (gl2ProjCentralizer 𝔫 γ)) =
        Nat.card (quatProjCentralizer D (D.K1Quat e 𝔫) δ ⧸
          (elemCentralizer δ).subgroupOf (quatProjCentralizer D (D.K1Quat e 𝔫) δ)) ∧
      0 < Nat.card (quatProjCentralizer D (D.K1Quat e 𝔫) δ ⧸
        (elemCentralizer δ).subgroupOf (quatProjCentralizer D (D.K1Quat e 𝔫) δ)) := by
  let K := D.K1Quat e 𝔫; let Z_G := gl2CenterUnitsIn 𝔫; let Z_D := D.centerUnitsIn K
  have hZ_G : ∀ z ∈ Z_G, ∀ g : GL (Fin 2) F, g * z = z * g := by
    rintro _ ⟨⟨a, rfl⟩, _⟩ g
    exact Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  have hZ_D : ∀ z ∈ Z_D, ∀ g : D.Carrierˣ, g * z = z * g := by
    rintro _ ⟨⟨a, rfl⟩, _⟩ g; exact Units.ext (Algebra.commutes a.val g.val).symm
  obtain ⟨χ_G, ⟨eG⟩, hG⟩ := proj_quot_iso_range Z_G (gl2ProjCentralizer 𝔫 γ) γ hZ_G fun _ ↦ Iff.rfl
  obtain ⟨χ_D, ⟨eD⟩, hD⟩ := proj_quot_iso_range Z_D (quatProjCentralizer D K δ) δ hZ_D fun _ ↦ Iff.rfl
  have hnc := quat_not_center_of_ell hγ htr hnrd
  have hm1_ne : (-1 : Fˣ) ≠ 1 := fun h ↦ (by norm_num : (-1 : F) ≠ 1) (congrArg Units.val h)
  have hG_or (z : Z_G) (hz : z ∈ χ_G.range) : z.1 = 1 ∨ z.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
    obtain ⟨t, ht⟩ := (hG z).mp hz; obtain ⟨⟨a, ha⟩, _⟩ := z.2
    have hdet := congrArg (fun u : GL (Fin 2) F ↦ u.det) ht
    simp only [map_mul, map_inv, ← ha, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
    have ha2 : (a : F) ^ 2 = 1 := congrArg Units.val (mul_right_cancel (b := γ.det)
      (by rw [← hdet, mul_assoc, mul_comm γ.det (t.det⁻¹), ← mul_assoc, mul_inv_cancel]) : a ^ 2 = 1)
    rcases mul_eq_zero.mp (by linear_combination ha2 : ((a : F) - 1) * ((a : F) + 1) = 0) with h | h
    · exact Or.inl (by rw [← ha, show a = 1 from Units.ext (sub_eq_zero.mp h), map_one])
    · exact Or.inr (by rw [← ha, show a = -1 from Units.ext (eq_neg_of_add_eq_zero_left h)])
  have hD_or (z : Z_D) (hz : z ∈ χ_D.range) : z.1 = 1 ∨ z.1 = D.centerUnitsHom (-1) := by
    obtain ⟨t, ht⟩ := (hD z).mp hz; obtain ⟨⟨a, ha⟩, _⟩ := z.2
    have hn := congrArg (fun u : D.Carrierˣ ↦ D.nrd u.val) ht
    change D.nrd (t.val * δ.val * t.inv) = D.nrd (z.1.val * δ.val) at hn
    have hnt : D.nrd t.val * D.nrd t.inv = 1 := by rw [← map_mul, t.val_inv, map_one]
    have hnz : D.nrd z.1.val = (a : F) ^ 2 := by rw [← ha]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
    have hnd : D.nrd δ.val ≠ 0 := fun h0 ↦ by
      have h1 : D.nrd (1 : D.Carrier) = 0 := by rw [← δ.val_inv, map_mul, h0, zero_mul]
      simp [QuatAlg.nrd, quatNrd] at h1
    have ha2 : (a : F) ^ 2 = 1 := mul_right_cancel₀ hnd
      (by rw [← hnz, ← map_mul, ← hn, map_mul, map_mul, mul_right_comm, hnt, one_mul])
    rcases mul_eq_zero.mp (by linear_combination ha2 : ((a : F) - 1) * ((a : F) + 1) = 0) with h | h
    · exact Or.inl (by rw [← ha, show a = 1 from Units.ext (sub_eq_zero.mp h), map_one])
    · exact Or.inr (by rw [← ha, show a = -1 from Units.ext (eq_neg_of_add_eq_zero_left h)])
  by_cases hm1 : Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) ∈ Z_G
  · have hm1_D : D.centerUnitsHom (-1) ∈ Z_D := (adelicSplitIso_centerUnitsIn_iff D e 𝔫 (-1)).mpr hm1
    let sG : Z_G := ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1), hm1⟩
    let sD : Z_D := ⟨D.centerUnitsHom (-1), hm1_D⟩
    have hsG1 : sG ≠ 1 := fun h ↦ hm1_ne (Units.ext (by
      simpa [sG, Matrix.GeneralLinearGroup.coe_scalar] using
        congrFun (congrFun (congrArg (fun u : Z_G ↦ (u.1 : Matrix (Fin 2) (Fin 2) F)) h) 0) 0))
    have hsD1 : sD ≠ 1 := fun h ↦ hm1_ne (Units.ext (by
      simpa [sD, QuatAlg.centerUnitsHom] using congrArg (fun u : Z_D ↦ u.1.val.re) h))
    obtain ⟨_, hcardG⟩ := card_subgroup_le_two χ_G.range sG hsG1 fun z hz ↦ (hG_or z hz).imp Subtype.ext Subtype.ext
    obtain ⟨_, hcardD⟩ := card_subgroup_le_two χ_D.range sD hsD1 fun z hz ↦ (hD_or z hz).imp Subtype.ext Subtype.ext
    have hiffG : sG ∈ χ_G.range ↔ Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = 0 := by
      rw [hG, gl2_conj_iff_trace_det_eq hγ,
        show Matrix.trace ((sG.1 * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
          -Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) by
          simp [sG, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two]; ring,
        show (sG.1 * γ).det = γ.det by simp [sG, Matrix.GeneralLinearGroup.det_scalar]]
      exact ⟨fun ⟨h, _⟩ ↦ (mul_eq_zero.mp (by linear_combination h : (2 : F) * _ = 0)).resolve_left two_ne_zero,
        fun h ↦ ⟨by simp [h], rfl⟩⟩
    have hiffD : sD ∈ χ_D.range ↔ D.trd δ.val = 0 := by
      rw [hD, indef_conj_iff_trd_nrd_eq D τ₀ hcurve hg hnc]
      have hval : (sD.1 * δ).val = -δ.val := by ext <;> simp [sD, QuatAlg.centerUnitsHom]
      rw [show D.trd (sD.1 * δ).val = -D.trd δ.val by rw [hval]; simp [QuatAlg.trd, quatTrd],
        show D.nrd (sD.1 * δ).val = D.nrd δ.val by rw [hval]; simp [QuatAlg.nrd, quatNrd]]
      exact ⟨fun ⟨h, _⟩ ↦ (mul_eq_zero.mp (by linear_combination h : (2 : F) * _ = 0)).resolve_left two_ne_zero,
        fun h ↦ ⟨by simp [h], rfl⟩⟩
    exact ⟨Finite.of_equiv _ eG.symm, Finite.of_equiv _ eD.symm,
      by rw [Nat.card_congr eG, Nat.card_congr eD, hcardG, hcardD, hiffG, hiffD, htr],
      by rw [Nat.card_congr eD, hcardD]; split_ifs <;> omega⟩
  · have hm1_D : D.centerUnitsHom (-1) ∉ Z_D := fun h ↦ hm1 ((adelicSplitIso_centerUnitsIn_iff D e 𝔫 (-1)).mp h)
    have heG1 : χ_G.range ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ 1,
      fun z ↦ Subtype.ext (Subtype.ext ((hG_or z.1 z.2).resolve_right fun h ↦ hm1 (h ▸ z.1.2)).symm), fun _ ↦ rfl⟩
    have heD1 : χ_D.range ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ 1,
      fun z ↦ Subtype.ext (Subtype.ext ((hD_or z.1 z.2).resolve_right fun h ↦ hm1_D (h ▸ z.1.2)).symm), fun _ ↦ rfl⟩
    have _ := Finite.of_equiv _ heG1.symm; have _ := Finite.of_equiv _ heD1.symm
    exact ⟨Finite.of_equiv _ eG.symm, Finite.of_equiv _ eD.symm,
      by rw [Nat.card_congr eG, Nat.card_congr eD, Nat.card_congr heG1, Nat.card_congr heD1],
      by rw [Nat.card_congr eD, Nat.card_congr heD1]; simp⟩

omit [IsTotallyReal F] in
lemma algebraMap_finAdele_injective : Function.Injective (algebraMap F 𝔸ᶠ[𝓞 F, F]) := by
  have h2_nu : ¬ IsUnit (2 : 𝓞 F) := by
    rintro ⟨u, hu⟩
    have h2O : (2 : 𝓞 F) * ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
      rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hval : algebraMap ℚ F (1 / 2 : ℚ) = algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
      rw [← map_ofNat (algebraMap ℚ F) 2, ← map_mul]; norm_num
      simpa [map_mul, map_ofNat] using (congrArg (algebraMap (𝓞 F) F) h2O).symm
    have hx : IsIntegral ℤ (algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) := ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F).2
    rw [← hval] at hx; obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hx)
    have h2k : (2 * k : ℤ) = 1 := Int.cast_injective (α := ℚ) (by
      push_cast; rw [show (k : ℚ) = algebraMap ℤ ℚ k from rfl, hk]; norm_num); omega
  obtain ⟨m, hm, hm2⟩ := Ideal.exists_le_maximal _
    (fun h ↦ h2_nu (Ideal.span_singleton_eq_top.mp h) : Ideal.span {(2 : 𝓞 F)} ≠ ⊤)
  let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm.isPrime, fun h0 ↦ by
    have h2m : (2 : 𝓞 F) ∈ m := hm2 (Ideal.subset_span rfl)
    rw [h0] at h2m; exact (two_ne_zero : (2 : 𝓞 F) ≠ 0) h2m⟩
  exact fun x y h ↦ (RingHom.injective (algebraMap F (New.LocField v)))
    ((FiniteAdeleRing.algebraMap_apply (𝓞 F) F x v).symm.trans
      ((congrArg (New.evalAt v) h).trans (FiniteAdeleRing.algebraMap_apply (𝓞 F) F y v)))

lemma gl2_one_zero_ne_zero {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) :
    (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := fun h0 ↦ by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := congrArg (realEmb τ) (show ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 -
      (γ : Matrix (Fin 2) (Fin 2) F) 1 1) ^ 2 = (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) ^ 2 - 4 * (γ.det : F) by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.trace_fin_two, Matrix.det_fin_two, h0]; ring)
  simp only [map_sub, map_pow, map_mul, map_ofNat] at h1
  linarith [hγ τ, sq_nonneg (realEmb τ ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) -
    realEmb τ ((γ : Matrix (Fin 2) (Fin 2) F) 1 1))]

omit [IsTotallyReal F] in
lemma quat_centralizer_span (D : QuatAlg F) {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits)
    {t : D.Carrierˣ} (ht : t ∈ elemCentralizer δ) : ∃ a b : F, t.val = a • 1 + b • δ.val := by
  let δ₀ := δ.val - δ.val.re • (1 : D.Carrier); let t₀ := t.val - t.val.re • (1 : D.Carrier)
  have hcomm : t₀ * δ₀ = δ₀ * t₀ := by
    have htv : t.val * δ.val = δ.val * t.val := congrArg Units.val ht
    simp only [t₀, δ₀, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
      smul_sub, smul_smul, htv, mul_comm δ.val.re t.val.re]; abel
  have hci := congrArg QuaternionAlgebra.imI hcomm; have hcj := congrArg QuaternionAlgebra.imJ hcomm
  have hck := congrArg QuaternionAlgebra.imK hcomm
  simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hci hcj hck
  rw [show δ₀.re = 0 by simp [δ₀], show t₀.re = 0 by simp [t₀]] at hci hcj hck
  have hij : t₀.imI * δ₀.imJ = t₀.imJ * δ₀.imI := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination hck : (2 : F) * (t₀.imI * δ₀.imJ - t₀.imJ * δ₀.imI) = 0)).resolve_left two_ne_zero)
  have hik : t₀.imI * δ₀.imK = t₀.imK * δ₀.imI := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination hcj : (2 : F) * D.a * (t₀.imI * δ₀.imK - t₀.imK * δ₀.imI) = 0)).resolve_left
      (mul_ne_zero two_ne_zero D.ha))
  have hjk : t₀.imJ * δ₀.imK = t₀.imK * δ₀.imJ := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -hci : (2 : F) * D.b * (t₀.imJ * δ₀.imK - t₀.imK * δ₀.imJ) = 0)).resolve_left
      (mul_ne_zero two_ne_zero D.hb))
  have hne : δ₀.imI ≠ 0 ∨ δ₀.imJ ≠ 0 ∨ δ₀.imK ≠ 0 := by
    by_contra! hall
    have hi0 : δ.val.imI = 0 := by simpa [δ₀] using hall.1
    have hj0 : δ.val.imJ = 0 := by simpa [δ₀] using hall.2.1
    have hk0 : δ.val.imK = 0 := by simpa [δ₀] using hall.2.2
    exact hnc ⟨Units.mk0 δ.val.re (fun h0 ↦ δ.ne_zero (QuaternionAlgebra.ext h0 hi0 hj0 hk0)),
      Units.ext (QuaternionAlgebra.ext rfl hi0.symm hj0.symm hk0.symm)⟩
  obtain ⟨b, hb⟩ : ∃ b : F, t₀ = b • δ₀ :=
    hne.elim (fun hi ↦ ⟨t₀.imI / δ₀.imI, QuaternionAlgebra.ext (by simp [t₀, δ₀]) (by simp [div_mul_cancel₀ _ hi])
        (by simp; field_simp [hi]; exact hij.symm) (by simp; field_simp [hi]; exact hik.symm)⟩)
      (fun h ↦ h.elim (fun hj ↦ ⟨t₀.imJ / δ₀.imJ, QuaternionAlgebra.ext (by simp [t₀, δ₀])
          (by simp; field_simp [hj]; exact hij) (by simp [div_mul_cancel₀ _ hj])
          (by simp; field_simp [hj]; exact hjk.symm)⟩)
        (fun hk ↦ ⟨t₀.imK / δ₀.imK, QuaternionAlgebra.ext (by simp [t₀, δ₀])
          (by simp; field_simp [hk]; exact hik) (by simp; field_simp [hk]; exact hjk)
          (by simp [div_mul_cancel₀ _ hk])⟩))
  refine ⟨t.val.re - b * δ.val.re, b, ?_⟩
  rw [show t.val = t.val.re • 1 + t₀ by ext <;> simp [t₀], hb]; ext <;> simp [δ₀]

lemma gl2_centralizer_span {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ)
    {s : GL (Fin 2) F} (hs : s ∈ elemCentralizer γ) :
    ∃ a b : F, (s : Matrix (Fin 2) (Fin 2) F) = a • 1 + b • (γ : Matrix (Fin 2) (Fin 2) F) := by
  have hc := gl2_one_zero_ne_zero hγ
  let b := (s : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let a := (s : Matrix (Fin 2) (Fin 2) F) 0 0 - b * (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  have hcomm : s.val * γ.val = γ.val * s.val := congrArg Units.val hs
  have h00 := congrFun (congrFun hcomm 0) 0; have h10 := congrFun (congrFun hcomm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  refine ⟨a, b, Matrix.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [a, b] <;>
    first | (field_simp [hc]; linear_combination h00) | exact (div_mul_cancel₀ _ hc).symm |
      (field_simp [hc]; linear_combination h10)

omit [IsTotallyReal F] in
lemma proj_testfn_inv {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A)
    (Z P : Subgroup H) [Z.Normal] (x : H) (hP : ∀ t ∈ P, t * x * t⁻¹ * x⁻¹ ∈ Z)
    (hZ_cent : ∀ z ∈ Z, ∀ y : H, z * y = y * z) (hZ_comm : ∀ z ∈ Z, ∀ g : A, g * ι z = ι z * g)
    (hZ_K : ∀ z ∈ Z, ι z ∈ K) {ψ : A → ℂ} (hψ : ∀ u ∈ K, ∀ g, ψ (u * g) = ψ g ∧ ψ (g * u) = ψ g) :
    ∀ g₁ g₂, (genDoubleCoset ι K P).r g₁ g₂ → ψ (g₁⁻¹ * ι x * g₁) = ψ (g₂⁻¹ * ι x * g₂) := by
  rintro g₁ g₂ ⟨t, u, rfl⟩
  let z : H := t.1⁻¹ * x * t.1 * x⁻¹
  have hz : z ∈ Z := by
    have h1 := ‹Z.Normal›.conj_mem _ (hP t.1 t.2) t.1⁻¹
    rwa [show t.1⁻¹ * (t.1 * x * t.1⁻¹ * x⁻¹) * t.1⁻¹⁻¹ = z⁻¹ by simp [z]; group, Subgroup.inv_mem_iff] at h1
  have htz : t.1⁻¹ * x * t.1 = x * z := by rw [← hZ_cent z hz x]; simp [z]
  have heq : (ι t.1 * g₁ * u.1)⁻¹ * ι x * (ι t.1 * g₁ * u.1) = u.1⁻¹ * (g₁⁻¹ * ι x * g₁) * ι z * u.1 := by
    rw [show (ι t.1 * g₁ * u.1)⁻¹ * ι x * (ι t.1 * g₁ * u.1) =
        u.1⁻¹ * (g₁⁻¹ * ι (t.1⁻¹ * x * t.1) * g₁) * u.1 by rw [map_mul, map_mul, map_inv]; group,
      htz, map_mul, show u.1⁻¹ * (g₁⁻¹ * (ι x * ι z) * g₁) * u.1 =
        u.1⁻¹ * (g₁⁻¹ * ι x * (ι z * g₁)) * u.1 by group, ← hZ_comm z hz g₁]; group
  conv_rhs => rw [heq, (hψ u.1 u.2 _).2, (hψ (ι z) (hZ_K z hz) _).2, mul_assoc, (hψ u.1⁻¹ (K.inv_mem u.2) _).1, ← mul_assoc]


end Lib.HilbertGalois
