module

public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
import Lib.HilbertGalois.Quaternion.ClassNumber
import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Support finiteness for definite elliptic orbital sums

Provides `finite_def_ell_support`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma finite_supp_quatTestFn_on_quot' (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (g₀ : D.QuatAdelic) :
    Set.Finite {x : D.Carrierˣ ⧸ D.centerUnitsIn K | φ (g₀⁻¹ * D.diagEmb x.out * g₀) ≠ 0} := by
  let Z := D.centerUnitsIn K; let Γ := D.cosetStab K g₀; let G := D.Carrierˣ ⧸ Z
  let H_q := Γ.map (QuotientGroup.mk' Z)
  have _ : Finite H_q := (cosetStab_image_finite_card D hdef K hopen hcpt g₀).1
  let ι_q : D.Carrierˣ ⧸ Γ → D.QuatAdelic ⧸ K := fun w ↦
    Quotient.liftOn' w (fun γ ↦ QuotientGroup.mk (g₀⁻¹ * D.diagEmb γ * g₀)) fun γ₁ γ₂ h ↦
      QuotientGroup.eq.mpr <| by
        rw [show (g₀⁻¹ * D.diagEmb γ₁ * g₀)⁻¹ * (g₀⁻¹ * D.diagEmb γ₂ * g₀) =
          g₀⁻¹ * D.diagEmb (γ₁⁻¹ * γ₂) * g₀ by rw [map_mul, map_inv]; group]
        exact quat_mem_cosetStab_iff.mp (QuotientGroup.leftRel_apply.mp h)
  have hι_inj : Function.Injective ι_q := fun w₁ w₂ h ↦ by
    induction w₁ using Quotient.inductionOn' with | h γ₁ =>
    induction w₂ using Quotient.inductionOn' with | h γ₂ =>
    apply QuotientGroup.eq.mpr; have hK := QuotientGroup.eq.mp h
    rw [show (g₀⁻¹ * D.diagEmb γ₁ * g₀)⁻¹ * (g₀⁻¹ * D.diagEmb γ₂ * g₀) =
      g₀⁻¹ * D.diagEmb (γ₁⁻¹ * γ₂) * g₀ by rw [map_mul, map_inv]; group] at hK
    exact quat_mem_cosetStab_iff.mpr hK
  let π_q : G → D.Carrierˣ ⧸ Γ := fun x ↦ Quotient.liftOn' x (QuotientGroup.mk (s := Γ)) fun _ _ h ↦
    QuotientGroup.eq.mpr (quat_centerUnitsIn_le_cosetStab g₀ (QuotientGroup.leftRel_apply.mp h))
  refine ((hφ.2.2.preimage hι_inj.injOn).biUnion fun w _ ↦
    Set.finite_range fun h : H_q ↦ QuotientGroup.mk w.out * h.1).subset fun x hx ↦ ?_
  have hx' : φ (g₀⁻¹ * D.diagEmb x.out * g₀) ≠ 0 := hx
  let w : D.Carrierˣ ⧸ Γ := π_q x
  have hπ_x : π_q (QuotientGroup.mk x.out) = w := by rw [QuotientGroup.out_eq']
  have hs : w.out⁻¹ * x.out ∈ Γ := QuotientGroup.eq.mp
    (by rw [QuotientGroup.out_eq']; exact hπ_x.symm)
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K (g₀⁻¹ * D.diagEmb w.out * g₀)
  have hφ_w : ι_q w ∈ {r : D.QuatAdelic ⧸ K | φ r.out ≠ 0} := by
    have hmk : ι_q w = QuotientGroup.mk (g₀⁻¹ * D.diagEmb w.out * g₀) := by
      (conv_lhs => rw [← QuotientGroup.out_eq' w]); rfl
    change φ (ι_q w).out ≠ 0; rw [hmk, hu, hφ.2.1 _ u.2]
    have h1 : g₀⁻¹ * D.diagEmb x.out * g₀ =
        (g₀⁻¹ * D.diagEmb w.out * g₀) * (g₀⁻¹ * D.diagEmb (w.out⁻¹ * x.out) * g₀) := by
      rw [show x.out = w.out * (w.out⁻¹ * x.out) by group, map_mul]; group
    rwa [h1, hφ.2.1 _ (quat_mem_cosetStab_iff.mp hs)] at hx'
  refine Set.mem_iUnion₂.mpr ⟨w, hφ_w, ⟨QuotientGroup.mk (w.out⁻¹ * x.out),
    Subgroup.mem_map_of_mem _ hs⟩, ?_⟩
  change QuotientGroup.mk (w.out * (w.out⁻¹ * x.out)) = x; rw [mul_inv_cancel_left, QuotientGroup.out_eq']

omit [NumberField F] [IsTotallyReal F] in
private lemma quat_nrd_unit_ne_zero (D : QuatAlg F) (u : D.Carrierˣ) : D.nrd u.1 ≠ 0 := by
  intro h0
  have hm : D.nrd u.1 * D.nrd (u⁻¹).1 = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [h0, zero_mul] at hm; exact one_ne_zero hm.symm

/-- Support finiteness of the orbital sum on a definite quaternion algebra. -/
theorem finite_def_ell_support (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (δ : D.Carrierˣ) :
    Set.Finite {q : Quotient (quatEllDoubleCosetSetoid D K δ) |
      φ (q.out⁻¹ * D.diagEmb δ * q.out) ≠ 0} := by
  let _ : Finite (QuatDoubleCoset D K) := D.finite_quatDoubleCoset_of_definite hdef K hopen
  let R := QuatDoubleCoset D K
  let Z := D.centerUnitsIn K
  let fR : Quotient (quatEllDoubleCosetSetoid D K δ) → R := fun q ↦ Quotient.mk _ q.out
  have hdec (q : Quotient (quatEllDoubleCosetSetoid D K δ)) :
      ∃ (γ : D.Carrierˣ) (k : K), q.out = D.diagEmb γ * (fR q).out * k.1 := by
    have hrel : (quatDoubleCosetSetoid D K).r (fR q).out q.out :=
      Quotient.exact (Quotient.out_eq (fR q))
    obtain ⟨γ, k, hgk⟩ := hrel
    exact ⟨γ, k, hgk⟩
  let γOf (q : Quotient (quatEllDoubleCosetSetoid D K δ)) : D.Carrierˣ := (hdec q).choose
  let Φ (q : Quotient (quatEllDoubleCosetSetoid D K δ)) : Σ _r : R, D.Carrierˣ ⧸ Z :=
    ⟨fR q, QuotientGroup.mk ((γOf q)⁻¹ * δ * γOf q)⟩
  have h_img : Set.Finite (Φ '' {q | φ (q.out⁻¹ * D.diagEmb δ * q.out) ≠ 0}) := by
    refine (Set.Finite.sigma Set.finite_univ fun r _ ↦
      finite_supp_quatTestFn_on_quot' D hdef K hopen hcpt hφ r.out).subset ?_
    rintro ⟨r, x⟩ ⟨q, hq, hΦ⟩
    have h1 : fR q = r := congrArg Sigma.fst hΦ
    have h2 : QuotientGroup.mk (s := Z) ((γOf q)⁻¹ * δ * γOf q) = x :=
      eq_of_heq (Sigma.ext_iff.mp hΦ).2
    refine ⟨Set.mem_univ _, ?_⟩
    obtain ⟨k, hqk⟩ := (hdec q).choose_spec
    change q.out = D.diagEmb (γOf q) * (fR q).out * k.1 at hqk
    have hq' : φ (q.out⁻¹ * D.diagEmb δ * q.out) ≠ 0 := hq
    have hconj : q.out⁻¹ * D.diagEmb δ * q.out =
        k.1⁻¹ * ((fR q).out⁻¹ * D.diagEmb ((γOf q)⁻¹ * δ * γOf q) * (fR q).out) * k.1 := by
      rw [hqk]; simp only [_root_.mul_inv_rev, map_mul, map_inv]; group
    rw [hconj, mul_assoc, hφ.1 _ (K.inv_mem k.2), hφ.2.1 _ k.2] at hq'
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z ((γOf q)⁻¹ * δ * γOf q)
    have hxz : (fR q).out⁻¹ * D.diagEmb x.out * (fR q).out =
        ((fR q).out⁻¹ * D.diagEmb ((γOf q)⁻¹ * δ * γOf q) * (fR q).out) * D.diagEmb z.1 := by
      rw [← h2]
      rw [hz, map_mul]
      have hzc := quat_diagEmb_center_comm D z.2.1 (fR q).out
      rw [mul_assoc ((fR q).out⁻¹), mul_assoc (D.diagEmb ((γOf q)⁻¹ * δ * γOf q)), ← hzc]
      group
    change φ (r.out⁻¹ * D.diagEmb x.out * r.out) ≠ 0
    rw [← h1, hxz, hφ.2.1 _ z.2.2]
    exact hq'
  let S_dom := {q : Quotient (quatEllDoubleCosetSetoid D K δ) | φ (q.out⁻¹ * D.diagEmb δ * q.out) ≠ 0}
  have hfib_fin : ∀ p : (Φ '' S_dom), Finite {q : S_dom // Φ q.1 = p.1} := by
    rintro ⟨⟨r, x⟩, ⟨q₀, _, hq₀_eq⟩⟩
    let u₀ : D.Carrierˣ := (γOf q₀)⁻¹ * δ * γOf q₀
    let g_inj : {q : S_dom // Φ q.1 = ⟨r, x⟩} → Bool :=
      fun q ↦ decide ((γOf q.1.1)⁻¹ * δ * γOf q.1.1 = u₀)
    refine Finite.of_injective g_inj ?_
    rintro ⟨⟨q₁, hq₁_s⟩, hq₁⟩ ⟨⟨q₂, hq₂_s⟩, hq₂⟩ hb
    have hr1 : fR q₁ = r := congrArg Sigma.fst hq₁
    have hr2 : fR q₂ = r := congrArg Sigma.fst hq₂
    have hsame_r : fR q₁ = fR q₂ := hr1.trans hr2.symm
    have heq_u : ∀ q, Φ q = ⟨r, x⟩ →
        ((γOf q)⁻¹ * δ * γOf q = u₀) ∨ ((γOf q)⁻¹ * δ * γOf q = -u₀) := by
      intro q hq
      have hmk_eq : QuotientGroup.mk (s := Z) ((γOf q)⁻¹ * δ * γOf q) =
          QuotientGroup.mk (s := Z) u₀ := by
        have h1' := (Sigma.ext_iff.mp hq).2
        have h2' := (Sigma.ext_iff.mp hq₀_eq).2
        exact (eq_of_heq h1').trans (eq_of_heq h2').symm
      let z : D.Carrierˣ := ((γOf q)⁻¹ * δ * γOf q)⁻¹ * u₀
      have hz : z ∈ Z := QuotientGroup.eq.mp hmk_eq
      have hz_eq : (γOf q)⁻¹ * δ * γOf q = u₀ * z⁻¹ := by simp [z]
      have hz_c : z⁻¹ ∈ D.centerUnits := (Z.inv_mem hz).1
      obtain ⟨c, hc⟩ := hz_c
      have hnrd_eq : D.nrd ((γOf q)⁻¹ * δ * γOf q).1 = D.nrd u₀.1 * D.nrd (z⁻¹).1 := by
        rw [hz_eq, Units.val_mul, map_mul]
      have hnrd_conj (g : D.Carrierˣ) : D.nrd (g⁻¹ * δ * g).1 = D.nrd δ.1 := by
        simp only [Units.val_mul, map_mul]
        rw [mul_comm (D.nrd (g⁻¹).1) (D.nrd δ.1), mul_assoc, ← map_mul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, map_one, mul_one]
      have hnrd_z : D.nrd (z⁻¹).1 = 1 := by
        have hmul : D.nrd δ.1 * D.nrd (z⁻¹).1 = D.nrd δ.1 * 1 := by
          calc D.nrd δ.1 * D.nrd (z⁻¹).1
              = D.nrd u₀.1 * D.nrd (z⁻¹).1 := by rw [hnrd_conj (γOf q₀)]
            _ = D.nrd ((γOf q)⁻¹ * δ * γOf q).1 := hnrd_eq.symm
            _ = D.nrd δ.1 * 1 := by rw [hnrd_conj (γOf q), mul_one]
        exact mul_left_cancel₀ (quat_nrd_unit_ne_zero D δ) hmul
      have hc2 : (c : F) ^ 2 = 1 := by
        have hcz : D.nrd (z⁻¹).1 = (c : F) ^ 2 := by
          rw [← hc]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
        exact hcz.symm.trans hnrd_z
      rcases sq_eq_one_iff.mp hc2 with hc1 | hc1
      · left; rw [hz_eq]; apply Units.ext
        rw [Units.val_mul, ← hc]
        simp [QuatAlg.centerUnitsHom, hc1, Algebra.algebraMap_eq_smul_one]
      · right; rw [hz_eq]; apply Units.ext
        rw [Units.val_mul, Units.val_neg, ← hc]
        simp [QuatAlg.centerUnitsHom, hc1, Algebra.algebraMap_eq_smul_one]
    have hconj_eq : (γOf q₁)⁻¹ * δ * γOf q₁ = (γOf q₂)⁻¹ * δ * γOf q₂ := by
      have h12 : decide ((γOf q₁)⁻¹ * δ * γOf q₁ = u₀) = decide ((γOf q₂)⁻¹ * δ * γOf q₂ = u₀) := hb
      rcases heq_u q₁ hq₁ with h1 | h1 <;> rcases heq_u q₂ hq₂ with h2 | h2
      · exact h1.trans h2.symm
      · have hf : decide ((γOf q₁)⁻¹ * δ * γOf q₁ = u₀) = true := decide_eq_true h1
        rw [hf] at h12
        refine absurd (of_decide_eq_true h12.symm) ?_
        rw [h2]
        intro heq
        have h0 : u₀.1 + u₀.1 = 0 := by
          calc u₀.1 + u₀.1 = (-u₀).1 + u₀.1 := congrArg (· + u₀.1) (congrArg Units.val heq.symm)
            _ = 0 := neg_add_cancel _
        have hu0 : u₀.1.re = 0 := (mul_eq_zero.mp (by
          have := congrArg QuaternionAlgebra.re h0; simpa [two_mul] using this)).resolve_left two_ne_zero
        exact u₀.ne_zero (QuaternionAlgebra.ext hu0
          ((mul_eq_zero.mp (by have := congrArg QuaternionAlgebra.imI h0; simpa [two_mul] using this)).resolve_left two_ne_zero)
          ((mul_eq_zero.mp (by have := congrArg QuaternionAlgebra.imJ h0; simpa [two_mul] using this)).resolve_left two_ne_zero)
          ((mul_eq_zero.mp (by have := congrArg QuaternionAlgebra.imK h0; simpa [two_mul] using this)).resolve_left two_ne_zero))
      · have hf : decide ((γOf q₂)⁻¹ * δ * γOf q₂ = u₀) = true := decide_eq_true h2
        rw [hf] at h12
        exact (of_decide_eq_true h12).trans h2.symm
      · exact h1.trans h2.symm
    suffices hq12 : q₁ = q₂ by subst hq12; rfl
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    apply Quotient.sound
    obtain ⟨k₁, hk₁⟩ := (hdec q₁).choose_spec
    obtain ⟨k₂, hk₂⟩ := (hdec q₂).choose_spec
    let t : D.Carrierˣ := γOf q₂ * (γOf q₁)⁻¹
    have ht : t ∈ elemCentralizer δ := by
      show t * δ = δ * t
      dsimp [t]
      calc γOf q₂ * (γOf q₁)⁻¹ * δ = γOf q₂ * ((γOf q₁)⁻¹ * δ * γOf q₁) * (γOf q₁)⁻¹ := by group
        _ = γOf q₂ * ((γOf q₂)⁻¹ * δ * γOf q₂) * (γOf q₁)⁻¹ := by rw [hconj_eq]
        _ = δ * (γOf q₂ * (γOf q₁)⁻¹) := by group
    have ht_proj : t ∈ quatProjCentralizer D K δ := by
      show t * δ * t⁻¹ * δ⁻¹ ∈ D.centerUnitsIn K
      have hcomm : t * δ * t⁻¹ * δ⁻¹ = 1 := by
        calc t * δ * t⁻¹ * δ⁻¹ = (t * δ) * t⁻¹ * δ⁻¹ := rfl
          _ = (δ * t) * t⁻¹ * δ⁻¹ := by rw [ht]
          _ = 1 := by group
      rw [hcomm]; exact (D.centerUnitsIn K).one_mem
    refine ⟨⟨t, ht_proj⟩, k₁⁻¹ * k₂, ?_⟩
    change q₂.out = D.diagEmb t * q₁.out * (k₁⁻¹ * k₂).1
    have hk₁' : q₁.out = D.diagEmb (γOf q₁) * (fR q₁).out * k₁.1 := hk₁
    have hk₂' : q₂.out = D.diagEmb (γOf q₂) * (fR q₂).out * k₂.1 := hk₂
    rw [hk₁', hk₂', ← hsame_r]
    simp only [t, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have _ : Finite (Φ '' S_dom) := h_img
  have hsub : ∀ {y₁ y₂ : Φ '' S_dom} (hy : y₁ = y₂)
      {u : {q : S_dom // Φ q.1 = y₁.1}} {v : {q : S_dom // Φ q.1 = y₂.1}},
      u ≍ v → u.1 = v.1 := by
    rintro y _ rfl u v huv; exact congrArg Subtype.val (eq_of_heq huv)
  exact Finite.of_injective (fun q : S_dom ↦ (⟨⟨Φ q.1, ⟨q.1, q.2, rfl⟩⟩, ⟨q, rfl⟩⟩ :
      Σ p : (Φ '' S_dom), {q : S_dom // Φ q.1 = p.1}))
    fun a b h ↦ hsub (Sigma.ext_iff.mp h).1 (Sigma.ext_iff.mp h).2

end Lib.HilbertGalois.SJL
