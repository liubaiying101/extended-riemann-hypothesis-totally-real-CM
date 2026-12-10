module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormula
public import Lib.HilbertGalois.Quaternion.IndefTraceMatchCentralizer
import Lib.HilbertGalois.Quaternion.ArchimedeanMatching
import Lib.HilbertGalois.Quaternion.IndefTraceMatchSpan
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma finite_adelic_orbital_eq_of_matching_indef (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F)
    (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) {δ : D.Carrierˣ}
    (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)) (hc' : IsTotallyImaginaryElliptic c'.out.out)
    (htr : D.trd δ.val = Matrix.trace (c'.out.out : Matrix (Fin 2) (Fin 2) F))
    (hnrd : D.nrd δ.val = (c'.out.out.det : F)) :
    ∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔫 c'.out.out),
        ((gl2EllStabCard 𝔫 c'.out.out q.out : ℂ)⁻¹) * φ (q.out⁻¹ * diagEmb c'.out.out * q.out) =
      ∑' q : Quotient (quatEllDoubleCosetSetoid D (D.K1Quat e 𝔫) δ),
        ((quatEllStabCard D (D.K1Quat e 𝔫) δ q.out : ℂ)⁻¹) *
          φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out)) := by
  let γ := c'.out.out; let K := D.K1Quat e 𝔫; let Z_D := D.centerUnitsIn K; let Z_G := gl2CenterUnitsIn 𝔫
  obtain ⟨hfinG_idx, hfinD_idx, hcard_eq, hcard_pos⟩ :=
    centralizer_index_eq_indef D τ₀ hcurve hg e 𝔫 hc' htr hnrd
  obtain ⟨h₀, θ, hh₀, hθ_conj, hθ_Z⟩ := centralizer_iso D e 𝔫 hc' htr hnrd
  let Ψ : D.QuatAdelic ≃ GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    ⟨fun g ↦ h₀ * e.toMulEquiv g, fun x ↦ e.toMulEquiv.symm (h₀⁻¹ * x), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hΨ_rel (g₁ g₂ : D.QuatAdelic) :
      (genDoubleCoset D.diagEmb K (elemCentralizer δ)).r g₁ g₂ ↔
        (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)).r (Ψ g₁) (Ψ g₂) :=
    ⟨fun ⟨t, u, h⟩ ↦ ⟨θ t, ⟨e.toMulEquiv u.1, u.2⟩, by dsimp [Ψ]; rw [h, map_mul, map_mul, hθ_conj t]; group⟩,
     fun ⟨s, u, h⟩ ↦
      let hu' : e.toMulEquiv.symm u.1 ∈ K := by
        change e.toMulEquiv (e.toMulEquiv.symm u.1) ∈ K1 𝔫; simp only [MulEquiv.apply_symm_apply]; exact u.2
      ⟨θ.symm s, ⟨e.toMulEquiv.symm u.1, hu'⟩, e.toMulEquiv.injective (mul_left_cancel (a := h₀) (by
        have hconj_symm : e.toMulEquiv (D.diagEmb (θ.symm s).1) = h₀⁻¹ * diagEmb s.1 * h₀ := by
          rw [hθ_conj (θ.symm s), θ.apply_symm_apply]
        calc h₀ * e.toMulEquiv g₂ = diagEmb s.1 * (h₀ * e.toMulEquiv g₁) * u.1 := h
          _ = h₀ * e.toMulEquiv (D.diagEmb (θ.symm s).1 * g₁ * e.toMulEquiv.symm u.1) := by
            simp only [map_mul, hconj_symm, MulEquiv.apply_symm_apply]; group))⟩⟩
  let eQuot : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ)) ≃
      Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)) :=
    { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (Ψ g)) fun _ _ h ↦ Quotient.sound ((hΨ_rel _ _).mp h)
      invFun := Quotient.lift (fun x ↦ Quotient.mk _ (Ψ.symm x)) fun _ _ h ↦
        Quotient.sound ((hΨ_rel _ _).mpr (by simpa using h))
      left_inv a := Quotient.inductionOn a fun g ↦ by dsimp; rw [Ψ.symm_apply_apply]
      right_inv b := Quotient.inductionOn b fun x ↦ by dsimp; rw [Ψ.apply_symm_apply] }
  have hS_mem (g : D.QuatAdelic) (t : elemCentralizer δ) :
      t.1 ∈ elemCentralizer δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb ↔
        (θ t).1 ∈ elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj (Ψ g)).toMonoidHom).comap diagEmb :=
    and_congr ⟨fun _ ↦ (θ t).2, fun _ ↦ t.2⟩
      ⟨fun ⟨k, hk, hkg⟩ ↦ ⟨e.toMulEquiv k, hk, by
        have hk' : D.diagEmb t.1 = g * k * g⁻¹ := hkg.symm
        have hconj := congrArg e.toMulEquiv hk'; rw [hθ_conj t, map_mul, map_mul, map_inv] at hconj
        change (Ψ g) * e.toMulEquiv k * (Ψ g)⁻¹ = diagEmb (θ t).1
        rw [show (Ψ g) * e.toMulEquiv k * (Ψ g)⁻¹ =
          h₀ * (e.toMulEquiv g * e.toMulEquiv k * (e.toMulEquiv g)⁻¹) * h₀⁻¹ by dsimp [Ψ]; group, ← hconj]; group⟩,
       fun ⟨k, hk, hkg⟩ ↦
        let hk' : e.toMulEquiv.symm k ∈ K := by
          change e.toMulEquiv (e.toMulEquiv.symm k) ∈ K1 𝔫; simp only [MulEquiv.apply_symm_apply]; exact hk
        ⟨e.toMulEquiv.symm k, hk', e.toMulEquiv.injective (by
          have hk'' : diagEmb (θ t).1 = (Ψ g) * k * (Ψ g)⁻¹ := hkg.symm
          change e.toMulEquiv (g * e.toMulEquiv.symm k * g⁻¹) = e.toMulEquiv (D.diagEmb t.1)
          rw [hθ_conj t, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply,
            show e.toMulEquiv g * k * (e.toMulEquiv g)⁻¹ = h₀⁻¹ * ((Ψ g) * k * (Ψ g)⁻¹) * h₀ by
              dsimp [Ψ]; group, ← hk''])⟩⟩
  let eStab (g : D.QuatAdelic) :
      (↥(elemCentralizer δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb) ⧸ Z_D.subgroupOf _) ≃
      (↥(elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj (Ψ g)).toMonoidHom).comap diagEmb) ⧸ Z_G.subgroupOf _) :=
    Equiv.ofBijective (Quotient.liftOn' · (fun t ↦ QuotientGroup.mk ⟨(θ ⟨t.1, t.2.1⟩).1, (hS_mem g ⟨t.1, t.2.1⟩).mp t.2⟩)
        fun t₁ t₂ h ↦ QuotientGroup.eq.mpr (by
          have ht : t₁⁻¹ * t₂ ∈ Z_D.subgroupOf _ := QuotientGroup.leftRel_apply.mp h
          have hmul : (θ (⟨t₁.1, t₁.2.1⟩⁻¹ * ⟨t₂.1, t₂.2.1⟩)).1 = (θ ⟨t₁.1, t₁.2.1⟩).1⁻¹ * (θ ⟨t₂.1, t₂.2.1⟩).1 := by
            rw [map_mul, map_inv]; rfl
          change (θ ⟨t₁.1, t₁.2.1⟩).1⁻¹ * (θ ⟨t₂.1, t₂.2.1⟩).1 ∈ Z_G; rw [← hmul]; exact (hθ_Z _).mp ht))
      ⟨fun a b h ↦ by
        induction a using Quotient.inductionOn' with | h t₁ =>
        induction b using Quotient.inductionOn' with | h t₂ =>
        change (QuotientGroup.mk ⟨(θ ⟨t₁.1, t₁.2.1⟩).1, (hS_mem g ⟨t₁.1, t₁.2.1⟩).mp t₁.2⟩ :
          ↥(elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj (Ψ g)).toMonoidHom).comap diagEmb) ⧸ Z_G.subgroupOf _) =
          QuotientGroup.mk ⟨(θ ⟨t₂.1, t₂.2.1⟩).1, (hS_mem g ⟨t₂.1, t₂.2.1⟩).mp t₂.2⟩ at h
        apply QuotientGroup.eq.mpr; have hG := QuotientGroup.eq.mp h
        have hmul : (θ (⟨t₁.1, t₁.2.1⟩⁻¹ * ⟨t₂.1, t₂.2.1⟩)).1 = (θ ⟨t₁.1, t₁.2.1⟩).1⁻¹ * (θ ⟨t₂.1, t₂.2.1⟩).1 := by
          rw [map_mul, map_inv]; rfl
        change (t₁.1⁻¹ * t₂.1) ∈ Z_D; exact (hθ_Z _).mpr (by rw [hmul]; exact hG),
       fun b ↦ by
        induction b using Quotient.inductionOn' with | h s =>
        let t := θ.symm ⟨s.1, s.2.1⟩
        refine ⟨QuotientGroup.mk ⟨t.1, (hS_mem g t).mpr (by simpa [t, θ.apply_symm_apply] using s.2)⟩,
          QuotientGroup.eq.mpr (by
            change (θ t).1⁻¹ * s.1 ∈ Z_G; rw [show (θ t).1 = s.1 from by dsimp [t]; rw [θ.apply_symm_apply],
              inv_mul_cancel]; exact Z_G.one_mem)⟩⟩
  have hfin_D (g : D.QuatAdelic) :
      Finite (↥(elemCentralizer δ ⊓ (K.map (MulAut.conj g).toMonoidHom).comap D.diagEmb) ⧸ Z_D.subgroupOf _) :=
    have _ := finite_gl2_toroidal_stab 𝔫 hc' (Ψ g)
    Finite.of_equiv _ (eStab g).symm
  have hZ_D_cent : ∀ z ∈ Z_D, ∀ x : D.Carrierˣ, z * x = x * z := fun z ⟨⟨a, ha⟩, _⟩ x ↦ by
    rw [← ha]; exact Units.ext (Algebra.commutes a.val x.val)
  have hZ_G_cent : ∀ z ∈ Z_G, ∀ x : GL (Fin 2) F, z * x = x * z := fun z ⟨⟨a, ha⟩, _⟩ x ↦ by
    rw [← ha]; exact Units.ext (Matrix.ext fun i j ↦ by
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  have hZ_D_comm : ∀ z ∈ Z_D, ∀ g : D.QuatAdelic, g * D.diagEmb z = D.diagEmb z * g := fun z ⟨⟨a, ha⟩, _⟩ g ↦ by
    apply Units.ext; simp only [Units.val_mul]
    change (g : D.AdelicRing) * (D.diagEmb z : D.AdelicRing) = (D.diagEmb z : D.AdelicRing) * (g : D.AdelicRing)
    rw [show (D.diagEmb z : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) by
      rw [← ha]; ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap], Algebra.commutes]
  have hZ_G_comm : ∀ z ∈ Z_G, ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], g * diagEmb z = diagEmb z * g :=
    fun z ⟨⟨a, ha⟩, _⟩ g ↦ by
      rw [← ha]; apply Units.ext; ext i j
      simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hZ_D_conj : ∀ p ∈ quatProjCentralizer D K δ, ∀ z ∈ Z_D, p * z * p⁻¹ ∈ Z_D := fun p _ z hz ↦ by
    rw [← hZ_D_cent z hz p, mul_inv_cancel_right]; exact hz
  have hZ_G_conj : ∀ p ∈ gl2ProjCentralizer 𝔫 γ, ∀ z ∈ Z_G, p * z * p⁻¹ ∈ Z_G := fun p _ z hz ↦ by
    rw [← hZ_G_cent z hz p, mul_inv_cancel_right]; exact hz
  have hfD_inv := proj_testfn_inv D.diagEmb K Z_D (quatProjCentralizer D K δ) δ (fun _ ht ↦ ht)
    hZ_D_cent hZ_D_comm (fun _ hz ↦ hz.2) (ψ := fun x ↦ φ (e.toMulEquiv x))
    (fun u hu g ↦ ⟨by rw [map_mul]; exact hφ.1 (e.toMulEquiv u) hu (e.toMulEquiv g),
      by rw [map_mul]; exact hφ.2.1 (e.toMulEquiv u) hu (e.toMulEquiv g)⟩)
  have hfG_inv := proj_testfn_inv diagEmb (K1 𝔫) Z_G (gl2ProjCentralizer 𝔫 γ) γ (fun _ ht ↦ ht)
    hZ_G_cent hZ_G_comm (fun _ hz ↦ hz.2) (fun u hu g ↦ ⟨hφ.1 u hu g, hφ.2.1 u hu g⟩)
  have heQuot_out (r : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ))) :
      eQuot r = Quotient.mk (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)) (Ψ r.out) := by
    (conv_lhs => rw [← Quotient.out_eq r]); rfl
  have hstab_eq (r : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ))) :
      genStabCard D.diagEmb K Z_D (elemCentralizer δ) r.out =
        genStabCard diagEmb (K1 𝔫) Z_G (elemCentralizer γ) (eQuot r).out := by
    rw [← genStabCard_eq_of_equiv diagEmb (K1 𝔫) Z_G (elemCentralizer γ)
      (fun q _ z hz ↦ by rw [← hZ_G_cent z hz q, mul_inv_cancel_right]; exact hz)
      (Quotient.exact ((heQuot_out r).symm.trans (Quotient.out_eq (eQuot r)).symm))]
    exact Nat.card_congr (eStab r.out)
  have hval_eq (r : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ))) :
      φ (e.toMulEquiv (r.out⁻¹ * D.diagEmb δ * r.out)) = φ ((eQuot r).out⁻¹ * diagEmb γ * (eQuot r).out) := by
    obtain ⟨s, u, hs⟩ := Quotient.exact ((heQuot_out r).symm.trans (Quotient.out_eq (eQuot r)).symm)
    have hs_comm : diagEmb s.1 * diagEmb γ = diagEmb γ * diagEmb s.1 := by rw [← map_mul, ← map_mul, s.2]
    have heq : (eQuot r).out⁻¹ * diagEmb γ * (eQuot r).out =
        u.1⁻¹ * (e.toMulEquiv (r.out⁻¹ * D.diagEmb δ * r.out)) * u.1 := by
      have hsγ : (diagEmb s.1)⁻¹ * diagEmb γ * diagEmb s.1 = diagEmb γ := by
        rw [mul_assoc, ← hs_comm, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hs, show (diagEmb s.1 * Ψ r.out * u.1)⁻¹ * diagEmb γ * (diagEmb s.1 * Ψ r.out * u.1) =
        u.1⁻¹ * ((e.toMulEquiv r.out)⁻¹ * (h₀⁻¹ * ((diagEmb s.1)⁻¹ * diagEmb γ * diagEmb s.1) * h₀) *
          e.toMulEquiv r.out) * u.1 by dsimp [Ψ]; group, hsγ, ← hh₀, map_mul, map_mul, map_inv]
    rw [heq, hφ.2.1 u.1 u.2, hφ.1 u.1⁻¹ ((K1 𝔫).inv_mem u.2)]
  have hsupp_G := finite_gl2_ell_support 𝔫 hφ c' hc'
  have hsupp_TG := (proj_doubleCoset_finite_iff diagEmb (K1 𝔫) (gl2ProjCentralizer 𝔫 γ) (elemCentralizer γ)
    (fun t ht ↦ by show t * γ * t⁻¹ * γ⁻¹ ∈ Z_G; rw [show t * γ = γ * t from ht]; simp)
    hfinG_idx _ hfG_inv).mp hsupp_G
  have hsupp_TD : Set.Finite {r : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ)) |
      φ (e.toMulEquiv (r.out⁻¹ * D.diagEmb δ * r.out)) ≠ 0} :=
    (hsupp_TG.image eQuot.symm).subset fun r hr ↦ ⟨eQuot r, by
      show φ ((eQuot r).out⁻¹ * diagEmb γ * (eQuot r).out) ≠ 0; rwa [← hval_eq r], eQuot.symm_apply_apply r⟩
  have hsupp_D := (proj_doubleCoset_finite_iff D.diagEmb K (quatProjCentralizer D K δ) (elemCentralizer δ)
    (fun t ht ↦ by show t * δ * t⁻¹ * δ⁻¹ ∈ Z_D; rw [show t * δ = δ * t from ht]; simp)
    hfinD_idx _ hfD_inv).mpr hsupp_TD
  have htsum_T : ∑' r : Quotient (genDoubleCoset D.diagEmb K (elemCentralizer δ)),
      (genStabCard D.diagEmb K Z_D (elemCentralizer δ) r.out : ℂ)⁻¹ *
        φ (e.toMulEquiv (r.out⁻¹ * D.diagEmb δ * r.out)) =
      ∑' r : Quotient (genDoubleCoset diagEmb (K1 𝔫) (elemCentralizer γ)),
        (genStabCard diagEmb (K1 𝔫) Z_G (elemCentralizer γ) r.out : ℂ)⁻¹ * φ (r.out⁻¹ * diagEmb γ * r.out) := by
    rw [← Equiv.tsum_eq eQuot]; exact tsum_congr fun r ↦ by rw [hstab_eq r, hval_eq r]
  have hUnfG := unfold_proj_orbital_sum diagEmb (K1 𝔫) Z_G (gl2ProjCentralizer 𝔫 γ) (elemCentralizer γ)
    (fun z hz ↦ hZ_G_cent z hz γ) (fun t ht ↦ by show t * γ * t⁻¹ * γ⁻¹ ∈ Z_G; rw [show t * γ = γ * t from ht]; simp)
    hZ_G_conj hfinG_idx (finite_gl2_toroidal_stab 𝔫 hc') _ hfG_inv hsupp_G
  have hUnfD := unfold_proj_orbital_sum D.diagEmb K Z_D (quatProjCentralizer D K δ) (elemCentralizer δ)
    (fun z hz ↦ hZ_D_cent z hz δ) (fun t ht ↦ by show t * δ * t⁻¹ * δ⁻¹ ∈ Z_D; rw [show t * δ = δ * t from ht]; simp)
    hZ_D_conj hfinD_idx hfin_D _ hfD_inv hsupp_D
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne' :
      (Nat.card (quatProjCentralizer D K δ ⧸ (elemCentralizer δ).subgroupOf (quatProjCentralizer D K δ)) : ℂ) ≠ 0)
    (by change _ * ∑' q : Quotient (genDoubleCoset diagEmb (K1 𝔫) (gl2ProjCentralizer 𝔫 γ)),
            (genStabCard diagEmb (K1 𝔫) Z_G (gl2ProjCentralizer 𝔫 γ) q.out : ℂ)⁻¹ *
              φ (q.out⁻¹ * diagEmb γ * q.out) =
          _ * ∑' q : Quotient (genDoubleCoset D.diagEmb K (quatProjCentralizer D K δ)),
            (genStabCard D.diagEmb K Z_D (quatProjCentralizer D K δ) q.out : ℂ)⁻¹ *
              φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out))
        rw [← hcard_eq, hUnfG, hcard_eq, hUnfD, htsum_T])

def indefConjTerm (D : QuatAlg F) (τ₀ : InfinitePlace F) (e : AdelicSplitIso D)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (δ : D.Carrierˣ) : ℂ :=
  (((finIdeleNorm (D.adelicNrd (D.diagEmb δ)) * realEmb τ₀ (D.nrd δ.val)) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
    (ellOrbital1D k (indefEllAngle D τ₀ δ) + ellOrbital1D k (-indefEllAngle D τ₀ δ)) *
    LinearMap.trace ℂ _ (D.indefWeightRep τ₀ (QuatWeight.parallel k) δ) *
    ∑' q : Quotient (quatEllDoubleCosetSetoid D (D.K1Quat e 𝔫) δ),
      ((quatEllStabCard D (D.K1Quat e 𝔫) δ q.out : ℂ)⁻¹) * φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ * q.out))

lemma ellOrbital1D_add_neg_pi_sub {k : ℕ} (hk : 3 ≤ k) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ellOrbital1D k (Real.pi - θ) + ellOrbital1D k (-(Real.pi - θ)) =
      (-1 : ℂ) ^ (k - 2) * (ellOrbital1D k θ + ellOrbital1D k (-θ)) := by
  have hsin' : Real.sin (Real.pi - θ) ≠ 0 := by simpa [Real.sin_pi_sub] using hsin
  rw [ellOrbital1D_add_neg_eq_neg_symTrace hk hsin', ellOrbital1D_add_neg_eq_neg_symTrace hk hsin]
  have hexp1 : Complex.exp (Complex.I * ((Real.pi : ℂ) - (θ : ℂ))) = -Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [show Complex.I * ((Real.pi : ℂ) - (θ : ℂ)) = (-(Complex.I * (θ : ℂ))) + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hexp2 : Complex.exp (-(Complex.I * ((Real.pi : ℂ) - (θ : ℂ)))) = -Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show -(Complex.I * ((Real.pi : ℂ) - (θ : ℂ))) = (Complex.I * (θ : ℂ)) - Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  let P : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])
  have hP_conj : P.val * !![Complex.exp (Complex.I * ((Real.pi - θ : ℝ) : ℂ)), 0;
      0, Complex.exp (-Complex.I * ((Real.pi - θ : ℝ) : ℂ))] * P.inv =
      (-1 : ℂ) • !![Complex.exp (Complex.I * (θ : ℂ)), 0; 0, Complex.exp (-Complex.I * (θ : ℂ))] := by
    have hPinv : P.inv = !![0, 1; 1, 0] := by
      apply Matrix.inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ext i j; rw [hPinv]; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, hexp1, hexp2]
  have hsmul (n : ℕ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix.trace (symMatrix n (c • A)) = c ^ n * Matrix.trace (symMatrix n A) := by
    have h1 : symMatrix n (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c ^ n • 1 := by
      ext i j
      have hmon : MvPolynomial.monomial (symExp n j) (1 : ℂ) =
          MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
        simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
      dsimp [symMatrix]; rw [hmon, map_mul, map_pow, map_pow,
        show symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (0 : Fin 2)) =
          MvPolynomial.C c * MvPolynomial.X 0 by simp [symLinHom],
        show symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (1 : Fin 2)) =
          MvPolynomial.C c * MvPolynomial.X 1 by simp [symLinHom], mul_pow, mul_pow,
        show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) *
            (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
          MvPolynomial.C (c ^ (n - j.1 + j.1)) * (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by
          rw [pow_add, map_mul, map_pow, map_pow]; ring,
        Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt), ← hmon, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      simp [Matrix.one_apply, show (symExp n j = symExp n i) ↔ i = j from
        ⟨fun h ↦ Fin.ext (by simpa [symExp] using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h).symm),
         fun h ↦ by subst h; rfl⟩]
    rw [show c • A = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A by simp, symMatrix_mul, h1,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [← trace_symMatrix_conj (k - 2) _ P, hP_conj, hsmul]; ring


end Lib.HilbertGalois
