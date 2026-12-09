module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalStab
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.QuatOrbitalRegroupingAux

/-!
# Regrouping the class-set trace formula by (twisted) conjugacy classes
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section Regrouping
variable {F L : Type} [Field F] [NumberField F]

/-- Global `τ_D`-twisted centralizer `{h ∈ Dˣ | h⁻¹ * δ * τ_D h = δ}` in `D.Carrierˣ`. -/
def globalTwistedCent (D : QuatAlg F) (τ_D : D.Carrierˣ →* D.Carrierˣ) (δ : D.Carrierˣ) :
    Subgroup D.Carrierˣ where
  carrier := {h | h⁻¹ * δ * τ_D h = δ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b)⁻¹ * δ * τ_D (a * b) = δ
    rw [map_mul, show (a * b)⁻¹ * δ * (τ_D a * τ_D b) = b⁻¹ * (a⁻¹ * δ * τ_D a) * τ_D b by group,
      ha, hb]
  inv_mem' {a} ha := by
    change a⁻¹⁻¹ * δ * τ_D a⁻¹ = δ
    rw [inv_inv, map_inv]
    calc a * δ * (τ_D a)⁻¹ = a * (a⁻¹ * δ * τ_D a) * (τ_D a)⁻¹ := by rw [ha]
      _ = δ := by group

omit [NumberField F] in
private lemma twistedConj_mk_eq (D : QuatAlg F) {x y a b : D.Carrierˣ}
    (h : x⁻¹ * y ∈ quatCenterSubgroup D) :
    (QuotientGroup.mk (a * y * b) : D.Carrierˣ ⧸ quatCenterSubgroup D) =
      QuotientGroup.mk (a * x * b) := by
  rcases h with ⟨z, hz⟩
  set c := Units.map (algebraMap F D.Carrier).toMonoidHom z
  have hy : y = x * c := by rw [hz]; group
  have hc : c * b = b * c := Units.ext (Algebra.commutes z.val b.val)
  rw [hy, ← mul_assoc a, mul_assoc (a * x), hc, ← mul_assoc]
  exact QuotientGroup.mk_mul_of_mem _ ⟨z, rfl⟩

/-- `τ_D`-twisted conjugacy equivalence relation on `D.Carrierˣ ⧸ quatCenterSubgroup D`. -/
def twistedConjSetoid (D : QuatAlg F) (τ_D : D.Carrierˣ →* D.Carrierˣ) :
    Setoid (D.Carrierˣ ⧸ quatCenterSubgroup D) where
  r q₁ q₂ := ∃ h : D.Carrierˣ, QuotientGroup.mk (h⁻¹ * q₁.out * τ_D h) = q₂
  iseqv := ⟨fun q ↦ ⟨1, by simp⟩,
    fun {q₁ q₂} ⟨h, hh⟩ ↦ ⟨h⁻¹, by
      have hm := QuotientGroup.eq.mp (hh.trans (Quotient.out_eq q₂).symm)
      rw [inv_inv, map_inv, twistedConj_mk_eq D hm,
        show h * (h⁻¹ * q₁.out * τ_D h) * (τ_D h)⁻¹ = q₁.out by group]
      exact Quotient.out_eq q₁⟩,
    fun {q₁ q₂ q₃} ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁ * h₂, by
      have hm := QuotientGroup.eq.mp (hh₁.trans (Quotient.out_eq q₂).symm)
      rw [← hh₂, twistedConj_mk_eq D hm, map_mul,
        show h₂⁻¹ * (h₁⁻¹ * q₁.out * τ_D h₁) * τ_D h₂ =
          (h₁ * h₂)⁻¹ * q₁.out * (τ_D h₁ * τ_D h₂) by group]⟩⟩

/-- When `re ≠ 0`, the stabilizer modulo center in `Dˣ` equals the centralizer (`id`), and in
`D_Lˣ` equals the `σ`-twisted centralizer modulo `Lˣ` (by Hilbert 90 for cyclic `L / F`). -/
theorem twisted_stab_mod_center_eq_of_trd_ne_zero [Field L] [NumberField L] [Algebra F L]
    (D : QuatAlg F) {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) :
    (∀ (γ h : D.Carrierˣ), γ.val.re ≠ 0 →
      QuotientGroup.mk (h⁻¹ * γ * h) = (QuotientGroup.mk γ : D.Carrierˣ ⧸ quatCenterSubgroup D) →
      h ∈ globalTwistedCent D (MonoidHom.id _) γ) ∧
    (∀ (δ h : (baseChangeQuat D L).Carrierˣ), (globalTwistedNorm D σ p δ).val.re ≠ 0 →
      QuotientGroup.mk (h⁻¹ * δ * galoisCarrier D σ h) =
        (QuotientGroup.mk δ : (baseChangeQuat D L).Carrierˣ ⧸
          quatCenterSubgroup (baseChangeQuat D L)) →
      ∃ z ∈ quatCenterSubgroup (baseChangeQuat D L),
        z * h ∈ globalTwistedCent (baseChangeQuat D L) (galoisCarrier D σ) δ) :=
  regroupingAux_twisted_stab_mod_center_eq_of_trd_ne_zero D hp hdeg σ hσ_ord

/-- **Orbit-stabilizer regrouping**: rewrites the class-set trace sum as a sum over twisted
conjugacy classes `cl` of `w δ` times the global twisted orbital sum over `H_δ \ Dˣ(𝔸^f) / ZK`. -/
theorem classSum_eq_sum_twistedConj_orbital (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (τ : D.QuatAdelic ≃* D.QuatAdelic) (τ_D : D.Carrierˣ →* D.Carrierˣ)
    (hτ_diag : ∀ γ : D.Carrierˣ, τ (D.diagEmb γ) = D.diagEmb (τ_D γ))
    (Φ : D.QuatAdelic → ℂ) (w : D.Carrierˣ → ℂ) :
    let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
    let Q := DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)
    Finite Q →
    (∀ c : Q, 0 < (quatCenterSubgroup D).relIndex
      ((ConjAct.toConjAct c.out • ZK).comap D.diagEmb)) →
    (∀ c : Q, {q : D.Carrierˣ ⧸ quatCenterSubgroup D |
      Φ (c.out⁻¹ * D.diagEmb q.out * τ c.out) ≠ 0}.Finite) →
    (∀ k ∈ ZK, τ k ∈ ZK) →
    (∀ k ∈ ZK, ∀ g : D.QuatAdelic, Φ (k⁻¹ * g * τ k) = Φ g) →
    (∀ z ∈ quatCenterSubgroup D, ∀ (δ : D.Carrierˣ) (g : D.QuatAdelic),
      Φ (D.diagEmb z * g) * w (z * δ) = Φ g * w δ) →
    (∀ h δ : D.Carrierˣ, w (h⁻¹ * δ * τ_D h) = w δ) →
    (∀ (δ : D.Carrierˣ) (g : D.QuatAdelic), Φ (g⁻¹ * D.diagEmb δ * τ g) ≠ 0 →
      ∀ h : D.Carrierˣ, QuotientGroup.mk (h⁻¹ * δ * τ_D h) =
        (QuotientGroup.mk δ : D.Carrierˣ ⧸ quatCenterSubgroup D) →
      ∃ z ∈ quatCenterSubgroup D, z * h ∈ globalTwistedCent D τ_D δ) →
    ∑ᶠ c : Q, ((quatCenterSubgroup D).relIndex
        ((ConjAct.toConjAct c.out • ZK).comap D.diagEmb) : ℂ)⁻¹ *
      ∑ᶠ q : D.Carrierˣ ⧸ quatCenterSubgroup D,
        Φ (c.out⁻¹ * D.diagEmb q.out * τ c.out) * w q.out =
    ∑ᶠ cl : Quotient (twistedConjSetoid D τ_D),
      let δ := cl.out.out
      let H_δ : Subgroup D.QuatAdelic := (globalTwistedCent D τ_D δ).map D.diagEmb
      let Z_δ : Subgroup D.QuatAdelic :=
        (globalTwistedCent D τ_D δ ⊓ quatCenterSubgroup D).map D.diagEmb
      w δ * ∑ᶠ x : DoubleCoset.Quotient (H_δ : Set D.QuatAdelic) (ZK : Set D.QuatAdelic),
        ((Z_δ.relIndex (H_δ ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹) *
          Φ (x.out⁻¹ * D.diagEmb δ * τ x.out) := by
  classical
  intro ZK Q hQ_fin hidx_pos hΦ_fin hτ_ZK hΦ_ZK hΦ_center hw_conj hstab_hyp
  let Z_D := quatCenterSubgroup D
  let S_of (g : D.QuatAdelic) : Subgroup D.Carrierˣ := (ConjAct.toConjAct g • ZK).comap D.diagEmb
  let H_of (δ : D.Carrierˣ) : Subgroup D.QuatAdelic := (globalTwistedCent D τ_D δ).map D.diagEmb
  let Z_of (δ : D.Carrierˣ) : Subgroup D.QuatAdelic := (globalTwistedCent D τ_D δ ⊓ Z_D).map D.diagEmb
  let f (g : D.QuatAdelic) (δ : D.Carrierˣ) : ℂ := Φ (g⁻¹ * D.diagEmb δ * τ g) * w δ
  have hf_zk (g : D.QuatAdelic) {k : D.QuatAdelic} (hk : k ∈ ZK) (δ : D.Carrierˣ) : f (g * k) δ = f g δ := by
    dsimp [f]; rw [mul_inv_rev, map_mul, show k⁻¹ * g⁻¹ * D.diagEmb δ * (τ g * τ k) = k⁻¹ * (g⁻¹ * D.diagEmb δ * τ g) * τ k by group, hΦ_ZK k hk]
  have hf_z (g : D.QuatAdelic) {z : D.Carrierˣ} (hz : z ∈ Z_D) (δ : D.Carrierˣ) : f g (z * δ) = f g δ := by
    dsimp [f]; rw [map_mul, show g⁻¹ * (D.diagEmb z * D.diagEmb δ) * τ g = (g⁻¹ * D.diagEmb z) * D.diagEmb δ * τ g by group,
      ← (regroupingAux_diagEmb_center_mem D hz).2 g⁻¹, show D.diagEmb z * g⁻¹ * D.diagEmb δ * τ g = D.diagEmb z * (g⁻¹ * D.diagEmb δ * τ g) by group]
    exact hΦ_center z hz δ _
  have hf_mk (g : D.QuatAdelic) {δ₁ δ₂ : D.Carrierˣ}
      (hq : (QuotientGroup.mk δ₁ : D.Carrierˣ ⧸ Z_D) = QuotientGroup.mk δ₂) : f g δ₁ = f g δ₂ := by
    have hz : δ₂⁻¹ * δ₁ ∈ Z_D := QuotientGroup.eq.mp hq.symm
    have hcomm : δ₂ * (δ₂⁻¹ * δ₁) = (δ₂⁻¹ * δ₁) * δ₂ := by rcases hz with ⟨a, ha⟩; rw [← ha]; exact Units.ext (Algebra.commutes _ _).symm
    rw [show δ₁ = (δ₂⁻¹ * δ₁) * δ₂ by rw [← hcomm]; group, hf_z g hz δ₂]
  have hf_diag (g : D.QuatAdelic) (h δ : D.Carrierˣ) : f (D.diagEmb h * g) δ = f g (h⁻¹ * δ * τ_D h) := by
    dsimp [f]; rw [mul_inv_rev, map_mul, hτ_diag, hw_conj]; congr 2; simp only [← map_inv]
    rw [show g⁻¹ * D.diagEmb h⁻¹ * D.diagEmb δ * (D.diagEmb (τ_D h) * τ g) = g⁻¹ * (D.diagEmb h⁻¹ * D.diagEmb δ * D.diagEmb (τ_D h)) * τ g by group,
      ← map_mul, ← map_mul]
  have hZ_le (g : D.QuatAdelic) : Z_D ≤ S_of g := fun z hz ↦ by
    obtain ⟨hmem, hcomm⟩ := regroupingAux_diagEmb_center_mem D hz
    change D.diagEmb z ∈ ConjAct.toConjAct g • ZK
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct,
      mul_assoc g⁻¹, hcomm g⁻¹⁻¹, ← mul_assoc, inv_inv, inv_mul_cancel, one_mul]
    exact Subgroup.mem_sup_left hmem
  have hZ_stab (δ : D.Carrierˣ) (S : Subgroup D.Carrierˣ) (hZS : Z_D ≤ S) :
      Z_D ≤ regroupingAux_subTwistedStab D τ_D S δ := fun z hz ↦
    ⟨hZS hz, by
      have hcomm : z⁻¹ * δ = δ * z⁻¹ := by rcases hz with ⟨a, rfl⟩; rw [← map_inv]; exact Units.ext (Algebra.commutes (a⁻¹ : Fˣ).val δ.val)
      rw [hcomm, mul_assoc]; exact QuotientGroup.eq.mpr (by simpa using Z_D.mul_mem (Z_D.inv_mem (regroupingAux_tau_D_mem_center D τ τ_D hτ_diag hz)) hz)⟩
  let suppL (c : Q) : Finset (D.Carrierˣ ⧸ Z_D) := (hΦ_fin c).toFinset
  let orbL (c : Q) : Finset (Quotient (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out))) :=
    (suppL c).image (Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out)))
  have hLHS_c (c : Q) : ((Z_D.relIndex (S_of c.out) : ℂ)⁻¹) * ∑ᶠ q : D.Carrierˣ ⧸ Z_D, f c.out q.out =
      ∑ o ∈ orbL c, ((Z_D.relIndex (regroupingAux_subTwistedStab D τ_D (S_of c.out) o.out.out) : ℂ)⁻¹) * f c.out o.out.out := by
    have hsupp_sub : (fun q : D.Carrierˣ ⧸ Z_D ↦ f c.out q.out).support ⊆ suppL c := fun q hq ↦ by
      simp only [Function.mem_support, ne_eq, f, mul_eq_zero, not_or] at hq; exact (hΦ_fin c).mem_toFinset.mpr hq.1
    rw [finsum_eq_sum_of_support_subset _ hsupp_sub,
      ← Finset.sum_fiberwise_of_maps_to (t := orbL c) (fun q hq ↦ Finset.mem_image_of_mem _ hq), Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have hconst (q : D.Carrierˣ ⧸ Z_D) (hqo : Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out)) q = o) :
        f c.out q.out = f c.out o.out.out := by
      rw [← Quotient.out_eq o] at hqo; obtain ⟨h, hS, hh⟩ := Quotient.exact hqo.symm
      have hk : c.out⁻¹ * D.diagEmb h * c.out ∈ ZK := by
        have hS' : D.diagEmb h ∈ ConjAct.toConjAct c.out • ZK := hS
        rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct] at hS'
      rw [← hf_mk c.out (hh.trans (Quotient.out_eq q).symm), ← hf_diag c.out h o.out.out,
        show D.diagEmb h * c.out = c.out * (c.out⁻¹ * D.diagEmb h * c.out) by group, hf_zk c.out hk]
    by_cases hf0 : f c.out o.out.out = 0
    · simp only [hf0, mul_zero]; rw [Finset.sum_eq_zero (fun q hq ↦ (hconst q (Finset.mem_filter.mp hq).2).trans hf0), mul_zero]
    · let F_o := (suppL c).filter (fun q ↦ Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out)) q = o)
      have hcard : F_o.card = (regroupingAux_subTwistedStab D τ_D (S_of c.out) o.out.out).relIndex (S_of c.out) := by
        let e : F_o ≃ {q : D.Carrierˣ ⧸ Z_D // Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out)) q = o} :=
          { toFun := fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2⟩
            invFun := fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨(hΦ_fin c).mem_toFinset.mpr (left_ne_zero_of_mul ((hconst q.1 q.2).symm ▸ hf0)), q.2⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_coe F_o, ← Nat.card_eq_fintype_card, Nat.card_congr e, regroupingAux_card_fiber_subTwistedConj]
      rw [Finset.sum_congr rfl (fun q hq ↦ hconst q (Finset.mem_filter.mp hq).2), Finset.sum_const, nsmul_eq_mul, hcard]
      have hmul_idx := Subgroup.relIndex_mul_relIndex Z_D (regroupingAux_subTwistedStab D τ_D (S_of c.out) o.out.out) (S_of c.out)
        (hZ_stab o.out.out (S_of c.out) (hZ_le c.out)) (fun _ h ↦ h.1)
      have hpos : (regroupingAux_subTwistedStab D τ_D (S_of c.out) o.out.out).relIndex (S_of c.out) ≠ 0 :=
        fun hz ↦ (hidx_pos c).ne' (by rw [← hmul_idx, hz, mul_zero])
      rw [← hmul_idx, Nat.cast_mul, mul_inv, ← mul_assoc, mul_assoc _ _ (f c.out o.out.out),
        mul_comm ((_ : ℂ)⁻¹), mul_assoc ((_ : ℂ)⁻¹)]; field_simp [Nat.cast_ne_zero.mpr hpos]
  let LIdx := (c : Q) × Quotient (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out))
  let RIdx := (cl : Quotient (twistedConjSetoid D τ_D)) × DoubleCoset.Quotient (H_of cl.out.out : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)
  have : Fintype Q := Fintype.ofFinite Q
  let I_L : Finset LIdx := (Finset.univ.sigma orbL).filter fun p ↦ f p.1.out p.2.out.out ≠ 0
  have hLHS : ∑ᶠ c : Q, ((Z_D.relIndex (S_of c.out) : ℂ)⁻¹) * ∑ᶠ q : D.Carrierˣ ⧸ Z_D, f c.out q.out =
      ∑ p ∈ I_L, ((Z_D.relIndex (regroupingAux_subTwistedStab D τ_D (S_of p.1.out) p.2.out.out) : ℂ)⁻¹) * f p.1.out p.2.out.out := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl (fun c _ ↦ hLHS_c c), Finset.sum_sigma']
    exact (Finset.sum_filter_of_ne fun _ _ hne ↦ right_ne_zero_of_mul hne).symm
  let toR (p : LIdx) : RIdx :=
    let cl := Quotient.mk (twistedConjSetoid D τ_D) p.2.out
    ⟨cl, DoubleCoset.mk (H_of cl.out.out) ZK (D.diagEmb (Quotient.exact (Quotient.out_eq cl)).choose * p.1.out)⟩
  let invR (p' : RIdx) : LIdx :=
    let c := DoubleCoset.mk D.diagEmb.range ZK p'.2.out
    let g₀ := (DoubleCoset.mk_out_eq_mul D.diagEmb.range ZK p'.2.out).choose_spec.1.choose⁻¹
    ⟨c, Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out)) (QuotientGroup.mk (g₀⁻¹ * p'.1.out.out * τ_D g₀))⟩
  have heq_sub (S₁ S₂ : Subgroup D.Carrierˣ) (hS : S₁ = S₂) (x y : D.Carrierˣ ⧸ Z_D) (hxy : (regroupingAux_subTwistedConjSetoid D τ_D S₁).r x y) :
      HEq (Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D S₁) x) (Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D S₂) y) := by
    subst hS; exact heq_of_eq (Quotient.sound hxy)
  have heq_dc (H₁ H₂ : Subgroup D.QuatAdelic) (hH : H₁ = H₂) (g₁ : D.QuatAdelic)
      (y : DoubleCoset.Quotient (H₂ : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)) (hy : DoubleCoset.mk H₂ ZK g₁ = y) :
      HEq (DoubleCoset.mk H₁ ZK g₁) y := by subst hH; exact heq_of_eq hy
  have htoR_rep (c : Q) (o : Quotient (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out))) :
      let cl := Quotient.mk (twistedConjSetoid D τ_D) o.out
      ∃ (h₀ h₁ : D.Carrierˣ) (k₁ : D.QuatAdelic),
        QuotientGroup.mk (h₀⁻¹ * cl.out.out * τ_D h₀) = o.out ∧
        h₁ ∈ globalTwistedCent D τ_D cl.out.out ∧ k₁ ∈ ZK ∧
        (toR ⟨c, o⟩).2.out = D.diagEmb (h₁ * h₀) * c.out * k₁ := by
    intro cl
    set h₀ := (Quotient.exact (Quotient.out_eq cl)).choose
    obtain ⟨_, ⟨h₁, hh₁, rfl⟩, k₁, hk₁, hx⟩ := DoubleCoset.mk_out_eq_mul (H_of cl.out.out) ZK (D.diagEmb h₀ * c.out)
    refine ⟨h₀, h₁, k₁, (Quotient.exact (Quotient.out_eq cl)).choose_spec, hh₁, hk₁, ?_⟩
    change (DoubleCoset.mk (H_of cl.out.out) ZK (D.diagEmb h₀ * c.out)).out = _; rw [hx, map_mul]; group
  have hinvR_rep (p' : RIdx) : ∃ (h₀ : D.Carrierˣ) (k₀ : D.QuatAdelic),
      k₀ ∈ ZK ∧ p'.2.out = D.diagEmb h₀ * (invR p').1.out * k₀ ∧
      (invR p').2 = Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D (S_of (invR p').1.out))
        (QuotientGroup.mk (h₀⁻¹ * p'.1.out.out * τ_D h₀)) := by
    dsimp [invR]; set hc := DoubleCoset.mk_out_eq_mul D.diagEmb.range ZK p'.2.out
    refine ⟨hc.choose_spec.1.choose⁻¹, hc.choose_spec.2.choose⁻¹, ZK.inv_mem hc.choose_spec.2.choose_spec.1, ?_, rfl⟩
    calc p'.2.out = hc.choose⁻¹ * (hc.choose * p'.2.out * hc.choose_spec.2.choose) * hc.choose_spec.2.choose⁻¹ := by group
      _ = hc.choose⁻¹ * (invR p').1.out * hc.choose_spec.2.choose⁻¹ := by rw [← hc.choose_spec.2.choose_spec.2]
      _ = D.diagEmb hc.choose_spec.1.choose⁻¹ * (invR p').1.out * hc.choose_spec.2.choose⁻¹ := by
        rw [map_inv]; exact congrArg (· * (invR p').1.out * hc.choose_spec.2.choose⁻¹) (congrArg Inv.inv hc.choose_spec.1.choose_spec.symm)
  have htoR_f (p : LIdx) : f (toR p).2.out (toR p).1.out.out = f p.1.out p.2.out.out := by
    rcases p with ⟨c, o⟩
    set cl := Quotient.mk (twistedConjSetoid D τ_D) o.out
    obtain ⟨h₀, h₁, k₁, hh₀, hh₁, hk₁, hx'⟩ := htoR_rep c o
    change f (toR ⟨c, o⟩).2.out cl.out.out = f c.out o.out.out
    rw [hx', hf_zk _ hk₁, map_mul, mul_assoc (D.diagEmb h₁), hf_diag _ h₁,
      (hh₁ : h₁⁻¹ * cl.out.out * τ_D h₁ = cl.out.out),
      hf_diag _ h₀, hf_mk c.out (hh₀.trans (Quotient.out_eq o.out).symm)]
  have hinvR_f (p' : RIdx) : f (invR p').1.out (invR p').2.out.out = f p'.2.out p'.1.out.out := by
    obtain ⟨h₀, k₀, hk₀, hx, ho⟩ := hinvR_rep p'
    set c := (invR p').1; set o := (invR p').2
    obtain ⟨h₁, h₁S, hh₁⟩ := Quotient.exact ((Quotient.out_eq o).trans ho)
    have hk₁ : c.out⁻¹ * D.diagEmb h₁ * c.out ∈ ZK := by
      have hS' : D.diagEmb h₁ ∈ ConjAct.toConjAct c.out • ZK := h₁S
      rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct] at hS'
    change f c.out o.out.out = f p'.2.out p'.1.out.out
    rw [← hf_zk c.out hk₁, show c.out * (c.out⁻¹ * D.diagEmb h₁ * c.out) = D.diagEmb h₁ * c.out by group,
      hf_diag c.out h₁, hf_mk c.out hh₁, ← hf_diag c.out h₀, ← hf_zk _ hk₀, ← hx]
  have hinv_to (p : LIdx) : invR (toR p) = p := by
    rcases p with ⟨c, o⟩
    set cl := Quotient.mk (twistedConjSetoid D τ_D) o.out
    obtain ⟨h₀, h₁, k₁, hh₀, hh₁, hk₁, hx'⟩ := htoR_rep c o
    have hc_eq : (invR (toR ⟨c, o⟩)).1 = c := by
      change DoubleCoset.mk D.diagEmb.range ZK (toR ⟨c, o⟩).2.out = c
      rw [hx']
      exact (DoubleCoset.eq (H := D.diagEmb.range) (K := ZK).mpr ⟨_, ⟨h₁ * h₀, rfl⟩, k₁, hk₁, rfl⟩).symm.trans
        (DoubleCoset.out_eq' c)
    obtain ⟨h', k', hk', hx_rep, ho'⟩ := hinvR_rep (toR ⟨c, o⟩)
    have hc_out : (invR (toR ⟨c, o⟩)).1.out = c.out := congrArg Quotient.out hc_eq
    have hx_eq : D.diagEmb h' * c.out * k' = D.diagEmb (h₁ * h₀) * c.out * k₁ := by rw [hx_rep, hc_out] at hx'; exact hx'
    let u := h'⁻¹ * (h₁ * h₀)
    have huS : u ∈ S_of c.out := by
      rw [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
      have hid : c.out⁻¹ * D.diagEmb u * c.out = k' * k₁⁻¹ := by
        dsimp [u]; simp only [map_mul, map_inv]
        calc c.out⁻¹ * ((D.diagEmb h')⁻¹ * (D.diagEmb h₁ * D.diagEmb h₀)) * c.out
            = c.out⁻¹ * (D.diagEmb h')⁻¹ * (D.diagEmb (h₁ * h₀) * c.out * k₁) * k₁⁻¹ := by simp only [map_mul]; group
          _ = c.out⁻¹ * (D.diagEmb h')⁻¹ * (D.diagEmb h' * c.out * k') * k₁⁻¹ := by rw [hx_eq]
          _ = k' * k₁⁻¹ := by group
      rw [hid]; exact ZK.mul_mem hk' (ZK.inv_mem hk₁)
    have hr : (regroupingAux_subTwistedConjSetoid D τ_D (S_of c.out)).r (QuotientGroup.mk (h'⁻¹ * cl.out.out * τ_D h')) o.out := by
      refine ⟨u, huS, ?_⟩
      have hconj : u⁻¹ * (h'⁻¹ * cl.out.out * τ_D h') * τ_D u = h₀⁻¹ * cl.out.out * τ_D h₀ := by
        dsimp [u]; simp only [mul_inv_rev, inv_inv, map_mul, map_inv]
        rw [show h₀⁻¹ * h₁⁻¹ * h' * (h'⁻¹ * cl.out.out * τ_D h') * ((τ_D h')⁻¹ * (τ_D h₁ * τ_D h₀)) =
          h₀⁻¹ * (h₁⁻¹ * cl.out.out * τ_D h₁) * τ_D h₀ by group, (hh₁ : h₁⁻¹ * cl.out.out * τ_D h₁ = cl.out.out)]
      have hmk := Quotient.out_eq' (QuotientGroup.mk (h'⁻¹ * cl.out.out * τ_D h') : D.Carrierˣ ⧸ Z_D)
      rw [twistedConj_mk_eq D (a := u⁻¹) (b := τ_D u) (QuotientGroup.eq.mp hmk.symm), hconj, hh₀]
    refine Sigma.ext hc_eq ?_
    rw [ho']
    have hS_eq : S_of (invR (toR ⟨c, o⟩)).1.out = S_of c.out := by rw [hc_out]
    exact (heq_sub _ _ hS_eq _ o.out (hS_eq.symm ▸ hr)).trans (heq_of_eq (Quotient.out_eq o))
  have hinvR_mem (p' : RIdx) (hp' : f p'.2.out p'.1.out.out ≠ 0) : invR p' ∈ I_L := by
    obtain ⟨h₀, k₀, hk₀, hx, ho⟩ := hinvR_rep p'
    have hfne : f (invR p').1.out (invR p').2.out.out ≠ 0 := by rw [hinvR_f]; exact hp'
    have hq₀_eq : (QuotientGroup.mk (QuotientGroup.mk (h₀⁻¹ * p'.1.out.out * τ_D h₀) : D.Carrierˣ ⧸ Z_D).out :
        D.Carrierˣ ⧸ Z_D) = QuotientGroup.mk (h₀⁻¹ * p'.1.out.out * τ_D h₀) := Quotient.out_eq' _
    have hq₀_ne : f (invR p').1.out (QuotientGroup.mk (h₀⁻¹ * p'.1.out.out * τ_D h₀) : D.Carrierˣ ⧸ Z_D).out ≠ 0 := by
      rw [hf_mk _ hq₀_eq, ← hf_diag _ h₀, ← hf_zk _ hk₀, ← hx]; exact hp'
    have hq₀_mem : QuotientGroup.mk (h₀⁻¹ * p'.1.out.out * τ_D h₀) ∈ suppL (invR p').1 :=
      (hΦ_fin (invR p').1).mem_toFinset.mpr (left_ne_zero_of_mul hq₀_ne)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, by rw [ho]; exact Finset.mem_image_of_mem _ hq₀_mem⟩, hfne⟩
  have hto_inv (p' : RIdx) (hp' : f p'.2.out p'.1.out.out ≠ 0) : toR (invR p') = p' := by
    rcases p' with ⟨cl, x⟩
    obtain ⟨h₀, k₀, hk₀, hx, ho⟩ := hinvR_rep ⟨cl, x⟩
    set c := (invR ⟨cl, x⟩).1; set o := (invR ⟨cl, x⟩).2
    obtain ⟨u, huS, hu_eq⟩ := Quotient.exact (ho.symm.trans (Quotient.out_eq o).symm)
    have hu_out : QuotientGroup.mk ((h₀ * u)⁻¹ * cl.out.out * τ_D (h₀ * u)) = o.out := by
      rw [← hu_eq, map_mul, mul_inv_rev,
        show u⁻¹ * h₀⁻¹ * cl.out.out * (τ_D h₀ * τ_D u) = u⁻¹ * (h₀⁻¹ * cl.out.out * τ_D h₀) * τ_D u by group,
        twistedConj_mk_eq D (QuotientGroup.eq.mp (Quotient.out_eq _))]
    have hcl_eq : Quotient.mk (twistedConjSetoid D τ_D) o.out = cl :=
      (Quotient.sound (⟨h₀ * u, hu_out⟩ : (twistedConjSetoid D τ_D).r cl.out o.out)).symm.trans (Quotient.out_eq cl)
    refine Sigma.ext hcl_eq ?_
    dsimp [toR]
    set cl' := Quotient.mk (twistedConjSetoid D τ_D) o.out
    have hh₁ := (Quotient.exact (Quotient.out_eq cl')).choose_spec
    set h₁ := (Quotient.exact (Quotient.out_eq cl')).choose
    have hh₁' : QuotientGroup.mk (h₁⁻¹ * cl.out.out * τ_D h₁) = o.out :=
      (congrArg (fun t : Quotient (twistedConjSetoid D τ_D) ↦ (QuotientGroup.mk (h₁⁻¹ * t.out.out * τ_D h₁) : D.Carrierˣ ⧸ Z_D)) hcl_eq).symm.trans hh₁
    let s := h₁ * (h₀ * u)⁻¹
    have hs_mk : QuotientGroup.mk (s⁻¹ * cl.out.out * τ_D s) = (QuotientGroup.mk cl.out.out : D.Carrierˣ ⧸ Z_D) := by
      simpa [s, map_mul, map_inv, mul_inv_rev, mul_assoc] using
        (twistedConj_mk_eq D (a := h₀ * u) (b := (τ_D (h₀ * u))⁻¹) (QuotientGroup.eq.mp (hh₁'.trans hu_out.symm))).symm
    obtain ⟨z, hz, hzs⟩ := hstab_hyp cl.out.out x.out (left_ne_zero_of_mul hp') s hs_mk
    let g_cent := z * s
    have h_u_zk : c.out⁻¹ * D.diagEmb u * c.out ∈ ZK := by
      have huS' : D.diagEmb u ∈ ConjAct.toConjAct c.out • ZK := huS
      rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct] at huS'
    have hdecomp : D.diagEmb h₁ * c.out = D.diagEmb g_cent * x.out * (k₀⁻¹ * (c.out⁻¹ * D.diagEmb u * c.out) * D.diagEmb z⁻¹) := by
      rw [show h₁ = z⁻¹ * g_cent * (h₀ * u) by dsimp [g_cent, s]; group, hx]; simp only [map_mul]
      rw [show D.diagEmb z⁻¹ * D.diagEmb g_cent * (D.diagEmb h₀ * D.diagEmb u) * c.out =
        D.diagEmb z⁻¹ * (D.diagEmb g_cent * (D.diagEmb h₀ * D.diagEmb u) * c.out) by group, (regroupingAux_diagEmb_center_mem D (Z_D.inv_mem hz)).2]; group
    have hk_tot : k₀⁻¹ * (c.out⁻¹ * D.diagEmb u * c.out) * D.diagEmb z⁻¹ ∈ ZK :=
      ZK.mul_mem (ZK.mul_mem (ZK.inv_mem hk₀) h_u_zk) (Subgroup.mem_sup_left (regroupingAux_diagEmb_center_mem D (Z_D.inv_mem hz)).1)
    exact heq_dc _ _ (congrArg (fun t : Quotient (twistedConjSetoid D τ_D) ↦ H_of t.out.out) hcl_eq) _ _ <| by
      change DoubleCoset.mk (H_of cl.out.out) ZK (D.diagEmb h₁ * c.out) = x
      rw [hdecomp]; exact (DoubleCoset.eq (H := H_of cl.out.out) (K := ZK).mpr ⟨_, ⟨g_cent, hzs, rfl⟩, _, hk_tot, rfl⟩).symm.trans (DoubleCoset.out_eq' x)
  have hidx_match (p : LIdx) (hp : p ∈ I_L) :
      Z_D.relIndex (regroupingAux_subTwistedStab D τ_D (S_of p.1.out) p.2.out.out) =
      (Z_of (toR p).1.out.out).relIndex (H_of (toR p).1.out.out ⊓ (ConjAct.toConjAct (toR p).2.out • ZK)) := by
    rcases p with ⟨c, o⟩
    obtain ⟨h₀, h₁, k₁, hh₀, hh₁, hk₁, hx'⟩ := htoR_rep c o
    exact regroupingAux_classSum_idx_match D ZK τ_D
      (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (hh₀.trans (Quotient.out_eq o.out).symm)
      hh₁ hk₁ hx' (hZ_le c.out) (hZ_stab o.out.out (S_of c.out) (hZ_le c.out))
      (hstab_hyp o.out.out c.out (left_ne_zero_of_mul (Finset.mem_filter.mp hp).2))
  let I_R : Finset RIdx := I_L.image toR
  have hRHS : (∑ᶠ cl : Quotient (twistedConjSetoid D τ_D), w cl.out.out *
        ∑ᶠ x : DoubleCoset.Quotient (H_of cl.out.out : Set D.QuatAdelic) (ZK : Set D.QuatAdelic),
          ((Z_of cl.out.out).relIndex (H_of cl.out.out ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ * Φ (x.out⁻¹ * D.diagEmb cl.out.out * τ x.out)) =
      ∑ p' ∈ I_R, ((Z_of p'.1.out.out).relIndex (H_of p'.1.out.out ⊓ (ConjAct.toConjAct p'.2.out • ZK)) : ℂ)⁻¹ * f p'.2.out p'.1.out.out := by
    have hcl_fin : (fun cl : Quotient (twistedConjSetoid D τ_D) ↦ w cl.out.out *
        ∑ᶠ x : DoubleCoset.Quotient (H_of cl.out.out : Set D.QuatAdelic) (ZK : Set D.QuatAdelic),
          ((Z_of cl.out.out).relIndex (H_of cl.out.out ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ * Φ (x.out⁻¹ * D.diagEmb cl.out.out * τ x.out)).support ⊆
        (I_R.image Sigma.fst : Finset _) := by
      intro cl hcl; simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hcl
      obtain ⟨x, hx⟩ : ∃ x : DoubleCoset.Quotient (H_of cl.out.out : Set D.QuatAdelic) (ZK : Set D.QuatAdelic),
          ((Z_of cl.out.out).relIndex (H_of cl.out.out ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ * Φ (x.out⁻¹ * D.diagEmb cl.out.out * τ x.out) ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hcl.2 (by simp [hnone])
      have hfne : f x.out cl.out.out ≠ 0 := mul_ne_zero (right_ne_zero_of_mul hx) hcl.1
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨invR ⟨cl, x⟩, hinvR_mem ⟨cl, x⟩ hfne, hto_inv ⟨cl, x⟩ hfne⟩))
    rw [finsum_eq_sum_of_support_subset _ hcl_fin]
    have hfib (cl : Quotient (twistedConjSetoid D τ_D)) : w cl.out.out *
        ∑ᶠ x : DoubleCoset.Quotient (H_of cl.out.out : Set D.QuatAdelic) (ZK : Set D.QuatAdelic),
          ((Z_of cl.out.out).relIndex (H_of cl.out.out ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ * Φ (x.out⁻¹ * D.diagEmb cl.out.out * τ x.out) =
        ∑ p' ∈ I_R with p'.1 = cl, ((Z_of p'.1.out.out).relIndex (H_of p'.1.out.out ⊓ (ConjAct.toConjAct p'.2.out • ZK)) : ℂ)⁻¹ * f p'.2.out p'.1.out.out := by
      by_cases hw0 : w cl.out.out = 0
      · simp only [hw0, zero_mul]
        exact (Finset.sum_eq_zero fun p' hp' ↦ by obtain ⟨_, hcl'⟩ := Finset.mem_filter.mp hp'; simp [f, hcl', hw0]).symm
      · have hpre : ((I_R : Set RIdx).preimage (fun x ↦ (⟨cl, x⟩ : RIdx))).Finite :=
          I_R.finite_toSet.preimage fun a _ b _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
        have hsupp_sub : (fun x : DoubleCoset.Quotient (H_of cl.out.out : Set D.QuatAdelic) (ZK : Set D.QuatAdelic) ↦
            ((Z_of cl.out.out).relIndex (H_of cl.out.out ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ * Φ (x.out⁻¹ * D.diagEmb cl.out.out * τ x.out)).support ⊆ hpre.toFinset :=
          fun x hx ↦ hpre.mem_toFinset.mpr (Finset.mem_image.mpr
            ⟨invR ⟨cl, x⟩, hinvR_mem ⟨cl, x⟩ (mul_ne_zero (right_ne_zero_of_mul hx) hw0), hto_inv ⟨cl, x⟩ (mul_ne_zero (right_ne_zero_of_mul hx) hw0)⟩)
        rw [finsum_eq_sum_of_support_subset _ hsupp_sub, Finset.mul_sum]
        refine Finset.sum_nbij' (fun x ↦ ⟨cl, x⟩) (fun p' ↦ if h : p'.1 = cl then h ▸ p'.2 else default)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨hpre.mem_toFinset.mp hx, rfl⟩)
          (fun p' hp' ↦ by obtain ⟨hp'R, hcl'⟩ := Finset.mem_filter.mp hp'; simp only [hcl', ↓reduceDIte]; exact hpre.mem_toFinset.mpr (by
            have : (⟨cl, hcl' ▸ p'.2⟩ : RIdx) = p' := Sigma.ext hcl'.symm (by cases hcl'; rfl)
            change (⟨cl, hcl' ▸ p'.2⟩ : RIdx) ∈ I_R; rw [this]; exact hp'R))
          (fun x _ ↦ by simp) (fun p' hp' ↦ by obtain ⟨_, hcl'⟩ := Finset.mem_filter.mp hp'; simp only [hcl', ↓reduceDIte]; exact Sigma.ext hcl'.symm (by cases hcl'; rfl))
          (fun x _ ↦ by dsimp only [f]; ring)
    simp_rw [hfib]; exact Finset.sum_fiberwise_of_maps_to (fun _ h ↦ Finset.mem_image_of_mem _ h) _
  rw [hLHS, hRHS, Finset.sum_image (fun a _ b _ h ↦ by simpa [hinv_to] using congrArg invR h)]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [hidx_match p hp, htoR_f p]

end Regrouping
end Lib.HilbertGalois.BaseChange
