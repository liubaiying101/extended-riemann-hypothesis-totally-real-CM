module

public import Lib.Base
public import Lib.ClassField.Places.GaloisDefs
public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Group
import Mathlib.Tactic.TypeStar

/-!
# General finite-index level-change primitives for elliptic orbital sums

* `gl2ProjCentralizer_eq_elemCentralizer_of_trace_ne_zero`: when `tr δ ≠ 0`,
  `gl2ProjCentralizer 𝔪 δ = elemCentralizer δ`.
* `orbitalSum_level_change`: general finite-index level-change identity for double-coset orbital
  sums `K₁ ≤ K₂`.
* `genStabCard_center_relIndex`: exact stabilizer cardinality scaling when enlarging `Z₁ ≤ Z₂`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
/-- For `δ ∈ GL₂(F)` with `tr δ ≠ 0`, `gl2ProjCentralizer 𝔪 δ = elemCentralizer δ`. -/
theorem gl2ProjCentralizer_eq_elemCentralizer_of_trace_ne_zero (𝔪 : (Ideal (𝓞 F))⁰)
    {δ : GL (Fin 2) F} (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0) :
    gl2ProjCentralizer 𝔪 δ = elemCentralizer δ := by
  ext t
  constructor
  · rintro ⟨⟨a, ha⟩, -⟩
    have h1 : t * δ * t⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) a * δ := by
      have ha' : t * δ * t⁻¹ * δ⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) a := ha.symm
      calc t * δ * t⁻¹ = (t * δ * t⁻¹ * δ⁻¹) * δ := by group
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) a * δ := by rw [ha']
    have htr_eq : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) =
        (a : F) * Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) := by
      have hL : Matrix.trace ((t * δ * t⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
          Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) := by
        rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]; simp
      have hR : Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin 2) a * δ : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) = (a : F) * Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) := by
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, mul_add]
      calc Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F)
          = Matrix.trace ((t * δ * t⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := hL.symm
        _ = Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin 2) a * δ : GL (Fin 2) F) :
              Matrix (Fin 2) (Fin 2) F) := by rw [h1]
        _ = (a : F) * Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) := hR
    have ha1 : a = 1 := Units.ext (mul_right_cancel₀ htr (by simpa using htr_eq.symm))
    rw [ha1, map_one, one_mul] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  · intro ht
    change t * δ * t⁻¹ * δ⁻¹ ∈ gl2CenterUnitsIn 𝔪
    have h1 : t * δ * t⁻¹ * δ⁻¹ = 1 := by
      have ht' : t * δ = δ * t := ht
      calc t * δ * t⁻¹ * δ⁻¹ = (t * δ) * t⁻¹ * δ⁻¹ := rfl
        _ = (δ * t) * t⁻¹ * δ⁻¹ := by rw [ht']
        _ = 1 := by group
    rw [h1]; exact one_mem _

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
/-- General finite-index level change `K₁ ≤ K₂` for double-coset orbital sums. -/
theorem orbitalSum_level_change {H A : Type*} [Group H] [Group A] (ι : H →* A)
    {K₁ K₂ : Subgroup A} (hK : K₁ ≤ K₂) (Z T : Subgroup H)
    (hZ : Z ≤ T ⊓ K₁.comap ι)
    (hZ_cent : ∀ z ∈ Z, ∀ h : H, z * h = h * z)
    (hZ_comm : ∀ z ∈ Z, ∀ a : A, ι z * a = a * ι z)
    [Finite (K₂ ⧸ K₁.subgroupOf K₂)]
    (hfin_S₂ : ∀ x : A, Finite (↥(T ⊓ (K₂.map (MulAut.conj x).toMonoidHom).comap ι) ⧸ Z.subgroupOf _))
    (f : A → ℂ)
    (hf_T : ∀ t ∈ T, ∀ x : A, f (ι t * x) = f x)
    (hf_K₁ : ∀ k ∈ K₁, ∀ x : A, f (x * k) = f x)
    (hsupp₂ : Set.Finite {q : Quotient (genDoubleCoset ι K₂ T) |
      ∃ k : K₂ ⧸ K₁.subgroupOf K₂, f (q.out * k.out.1) ≠ 0}) :
    ∑' p : Quotient (genDoubleCoset ι K₁ T),
        (genStabCard ι K₁ Z T p.out : ℂ)⁻¹ * f p.out =
      ∑' q : Quotient (genDoubleCoset ι K₂ T),
        (genStabCard ι K₂ Z T q.out : ℂ)⁻¹ *
          ∑' k : K₂ ⧸ K₁.subgroupOf K₂, f (q.out * k.out.1) := by
  let _ : Fintype (K₂ ⧸ K₁.subgroupOf K₂) := Fintype.ofFinite _
  have hZ_conj : ∀ t ∈ T, ∀ z ∈ Z, t * z * t⁻¹ ∈ Z := fun t _ z hz ↦ by
    rw [← hZ_cent z hz t, mul_inv_cancel_right]; exact hz
  have hf_rel {x₁ x₂ : A} (h : (genDoubleCoset ι K₁ T).r x₁ x₂) : f x₁ = f x₂ := by
    obtain ⟨t, u, rfl⟩ := h; rw [hf_K₁ u.1 u.2, hf_T t.1 t.2]
  let X := K₂ ⧸ K₁.subgroupOf K₂
  let S₂ (x : A) : Subgroup H := T ⊓ (K₂.map (MulAut.conj x).toMonoidHom).comap ι
  have hZ_norm (x : A) : (Z.subgroupOf (S₂ x)).Normal := ⟨fun {n} hn g ↦ hZ_conj g.1 g.2.1 n.1 hn⟩
  let Gx (x : A) := S₂ x ⧸ Z.subgroupOf (S₂ x)
  have hconj_K2 (x : A) (s : S₂ x) : x⁻¹ * ι s.1 * x ∈ K₂ := by
    obtain ⟨v, hv, hvx⟩ := s.2.2; have h1 : x * v * x⁻¹ = ι s.1 := hvx
    simpa [← h1, mul_assoc] using hv
  let actGx (x : A) : MulAction (Gx x) X :=
    let _ := hZ_norm x
    { smul g k := Quotient.liftOn' g (fun s ↦ (⟨x⁻¹ * ι s.1 * x, hconj_K2 x s⟩ : K₂) • k)
        fun s₁ s₂ hs ↦ by
          have hz : (s₁⁻¹ * s₂).1 ∈ Z := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hs)
          induction k using Quotient.inductionOn' with | h u =>
          apply QuotientGroup.eq.mpr
          change ((x⁻¹ * ι s₁.1 * x * u.1)⁻¹ * (x⁻¹ * ι s₂.1 * x * u.1)) ∈ K₁
          have h1 : (x⁻¹ * ι s₁.1 * x * u.1)⁻¹ * (x⁻¹ * ι s₂.1 * x * u.1) = ι (s₁⁻¹ * s₂).1 := by
            have hcz := hZ_comm _ hz (x * u.1)
            rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] at hcz ⊢
            calc (x⁻¹ * ι s₁.1 * x * u.1)⁻¹ * (x⁻¹ * ι s₂.1 * x * u.1)
                = u.1⁻¹ * x⁻¹ * ((ι s₁.1)⁻¹ * ι s₂.1 * (x * u.1)) := by group
              _ = u.1⁻¹ * x⁻¹ * ((x * u.1) * ((ι s₁.1)⁻¹ * ι s₂.1)) := by rw [hcz]
              _ = (ι s₁.1)⁻¹ * ι s₂.1 := by group
          rw [h1]; exact (hZ hz).2
      one_smul k := by
        change (⟨x⁻¹ * ι 1 * x, hconj_K2 x 1⟩ : K₂) • k = k
        have h1 : (⟨x⁻¹ * ι 1 * x, hconj_K2 x 1⟩ : K₂) = 1 := Subtype.ext (by simp)
        rw [h1, one_smul]
      mul_smul g₁ g₂ k := by
        induction g₁ using Quotient.inductionOn' with | h s₁ =>
        induction g₂ using Quotient.inductionOn' with | h s₂ =>
        change (⟨x⁻¹ * ι (s₁ * s₂).1 * x, hconj_K2 x (s₁ * s₂)⟩ : K₂) • k =
          (⟨x⁻¹ * ι s₁.1 * x, hconj_K2 x s₁⟩ : K₂) • (⟨x⁻¹ * ι s₂.1 * x, hconj_K2 x s₂⟩ : K₂) • k
        have hm : (⟨x⁻¹ * ι (s₁ * s₂).1 * x, hconj_K2 x (s₁ * s₂)⟩ : K₂) =
            ⟨x⁻¹ * ι s₁.1 * x, hconj_K2 x s₁⟩ * ⟨x⁻¹ * ι s₂.1 * x, hconj_K2 x s₂⟩ :=
          Subtype.ext (by simp [map_mul, mul_assoc])
        rw [hm, mul_smul] }
  let π : Quotient (genDoubleCoset ι K₁ T) → Quotient (genDoubleCoset ι K₂ T) :=
    Quotient.map' id fun _ _ ⟨t, u, h⟩ ↦ ⟨t, ⟨u.1, hK u.2⟩, h⟩
  have hπ_mk (p : Quotient (genDoubleCoset ι K₁ T)) :
      π p = Quotient.mk (genDoubleCoset ι K₂ T) p.out := congrArg π (Quotient.out_eq p).symm
  let eFib (q : Quotient (genDoubleCoset ι K₂ T)) :
      {p : Quotient (genDoubleCoset ι K₁ T) // π p = q} ≃
        Quotient (let _ := hZ_norm q.out; let _ := actGx q.out; MulAction.orbitRel (Gx q.out) X) :=
    let _ := hZ_norm q.out; let _ := actGx q.out
    { toFun := fun ⟨p, hp⟩ ↦
        let hrel := Quotient.exact ((Quotient.out_eq q).trans (hp.symm.trans (hπ_mk p)))
        Quotient.mk (MulAction.orbitRel (Gx q.out) X) (QuotientGroup.mk hrel.choose_spec.choose)
      invFun := Quotient.lift (s := MulAction.orbitRel (Gx q.out) X)
        (fun k ↦ ⟨Quotient.mk (genDoubleCoset ι K₁ T) (q.out * k.out.1),
          (Quotient.sound (s := genDoubleCoset ι K₂ T) ⟨1, k.out, by simp⟩).symm.trans (Quotient.out_eq q)⟩)
        fun k₁ k₂ hk ↦ Subtype.ext (Quotient.sound (s := genDoubleCoset ι K₁ T) (by
          obtain ⟨g, hg⟩ := hk
          induction g using Quotient.inductionOn' with | h s =>
          have hmem : ((⟨q.out⁻¹ * ι s.1 * q.out, hconj_K2 q.out s⟩ : K₂) * k₂.out)⁻¹ * k₁.out ∈
              K₁.subgroupOf K₂ := by
            have hmk : (QuotientGroup.mk ((⟨q.out⁻¹ * ι s.1 * q.out, hconj_K2 q.out s⟩ : K₂) * k₂.out) : X) =
                QuotientGroup.mk k₁.out :=
              (congrArg ((⟨q.out⁻¹ * ι s.1 * q.out, hconj_K2 q.out s⟩ : K₂) • ·) (QuotientGroup.out_eq' k₂)).trans
                (hg.trans (QuotientGroup.out_eq' k₁).symm)
            exact QuotientGroup.eq.mp hmk
          refine ⟨⟨s.1⁻¹, T.inv_mem s.2.1⟩, ⟨_, K₁.inv_mem hmem⟩, ?_⟩
          change q.out * k₂.out.1 = ι s.1⁻¹ * (q.out * k₁.out.1) *
            (((q.out⁻¹ * ι s.1 * q.out * k₂.out.1)⁻¹ * k₁.out.1)⁻¹)
          rw [map_inv]; group))
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (by
        dsimp only
        let hrel := Quotient.exact ((Quotient.out_eq q).trans (hp.symm.trans (hπ_mk p)))
        let t := hrel.choose; let u : K₂ := hrel.choose_spec.choose
        have htu : p.out = ι t.1 * q.out * u.1 := hrel.choose_spec.choose_spec
        let k₀ : X := QuotientGroup.mk u
        obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K₁.subgroupOf K₂) u
        change Quotient.mk (genDoubleCoset ι K₁ T) (q.out * k₀.out.1) = p
        rw [← Quotient.out_eq p]
        refine Quotient.sound (s := genDoubleCoset ι K₁ T) ⟨t, ⟨k.1.1⁻¹, K₁.inv_mem k.2⟩, ?_⟩
        have hk' : k₀.out.1 = u.1 * k.1.1 := congrArg Subtype.val hk
        rw [htu, hk']; group)
      right_inv := fun ω ↦ by
        induction ω using Quotient.inductionOn' with | h k =>
        dsimp only
        let p : Quotient (genDoubleCoset ι K₁ T) := Quotient.mk _ (q.out * k.out.1)
        have hp : π p = q :=
          (Quotient.sound (s := genDoubleCoset ι K₂ T) ⟨1, k.out, by simp⟩).symm.trans (Quotient.out_eq q)
        let hrel := Quotient.exact ((Quotient.out_eq q).trans (hp.symm.trans (hπ_mk p)))
        let t := hrel.choose; let u : K₂ := hrel.choose_spec.choose
        have htu : p.out = ι t.1 * q.out * u.1 := hrel.choose_spec.choose_spec
        obtain ⟨t₁, u₁, hp_out⟩ := Quotient.exact (Quotient.out_eq p)
        have hs_mem : (t₁ * t).1 ∈ S₂ q.out := ⟨T.mul_mem t₁.2 t.2, k.out.1 * u₁.1⁻¹ * u.1⁻¹,
          K₂.mul_mem (K₂.mul_mem k.out.2 (K₂.inv_mem (hK u₁.2))) (K₂.inv_mem u.2), by
            change q.out * (k.out.1 * u₁.1⁻¹ * u.1⁻¹) * q.out⁻¹ = ι (t₁.1 * t.1)
            rw [map_mul, ← mul_assoc q.out, ← mul_assoc q.out, hp_out, htu]; group⟩
        apply Quotient.sound (s := MulAction.orbitRel (Gx q.out) X)
        change ∃ g : Gx q.out, g • k = QuotientGroup.mk u
        refine ⟨QuotientGroup.mk ⟨(t₁ * t).1⁻¹, (S₂ q.out).inv_mem hs_mem⟩, ?_⟩
        change (⟨q.out⁻¹ * ι (t₁ * t).1⁻¹ * q.out, _⟩ : K₂) • k = QuotientGroup.mk u
        rw [← QuotientGroup.out_eq' k]; apply QuotientGroup.eq.mpr
        change ((q.out⁻¹ * ι (t₁ * t).1⁻¹ * q.out) * k.out.1)⁻¹ * u.1 ∈ K₁
        have h1 : ι (t₁ * t).1 * q.out * u.1 * u₁.1 = q.out * k.out.1 := by
          rw [hp_out, htu, Subgroup.coe_mul, map_mul]; group
        have heq_u : ((q.out⁻¹ * ι (t₁ * t).1⁻¹ * q.out) * k.out.1)⁻¹ * u.1 = u₁.1⁻¹ := by
          rw [map_inv]
          calc (q.out⁻¹ * (ι (t₁ * t).1)⁻¹ * q.out * k.out.1)⁻¹ * u.1
              = (q.out⁻¹ * (ι (t₁ * t).1)⁻¹ * (ι (t₁ * t).1 * q.out * u.1 * u₁.1))⁻¹ * u.1 := by
                rw [mul_assoc (q.out⁻¹ * (ι (t₁ * t).1)⁻¹), h1]
            _ = u₁.1⁻¹ := by group
        rw [heq_u]; exact K₁.inv_mem u₁.2 }
  have hsupp₁ : Set.Finite {p : Quotient (genDoubleCoset ι K₁ T) | f p.out ≠ 0} := by
    refine (hsupp₂.biUnion (t := fun q ↦ {p | π p = q}) fun q _ ↦ ?_).subset fun p hp ↦ ?_
    · have _ : Finite {p : Quotient (genDoubleCoset ι K₁ T) // π p = q} := Finite.of_equiv _ (eFib q).symm
      exact Set.toFinite _
    · refine Set.mem_iUnion₂.mpr ⟨π p, ?_, rfl⟩
      obtain ⟨t, u, hu⟩ := Quotient.exact ((Quotient.out_eq (π p)).trans (hπ_mk p))
      let k : X := QuotientGroup.mk u
      obtain ⟨k₁, hk₁⟩ := QuotientGroup.mk_out_eq_mul (K₁.subgroupOf K₂) u
      refine ⟨k, ?_⟩
      have hk' : k.out.1 = u.1 * k₁.1.1 := congrArg Subtype.val hk₁
      rwa [hk', ← mul_assoc, hf_K₁ k₁.1.1 k₁.2, ← hf_T t.1 t.2, ← mul_assoc, ← hu]
  let s₂ := hsupp₂.toFinset; let s₁ := hsupp₁.toFinset
  rw [tsum_eq_sum (s := s₁) fun p hp ↦ by
      have h0 : f p.out = 0 := by by_contra hne; exact hp (hsupp₁.mem_toFinset.mpr hne)
      simp [h0],
    tsum_eq_sum (s := s₂) fun q hq ↦ by
      have h0 : ∀ k : X, f (q.out * k.out.1) = 0 := fun k ↦ by
        by_contra hne; exact hq (hsupp₂.mem_toFinset.mpr ⟨k, hne⟩)
      simp [h0]]
  have hmaps : ∀ p ∈ s₁, π p ∈ s₂ := fun p hp ↦ by
    have hne : f p.out ≠ 0 := hsupp₁.mem_toFinset.mp hp
    obtain ⟨t, u, hu⟩ := Quotient.exact ((Quotient.out_eq (π p)).trans (hπ_mk p))
    let k : X := QuotientGroup.mk u
    obtain ⟨k₁, hk₁⟩ := QuotientGroup.mk_out_eq_mul (K₁.subgroupOf K₂) u
    refine hsupp₂.mem_toFinset.mpr ⟨k, ?_⟩
    have hk' : k.out.1 = u.1 * k₁.1.1 := congrArg Subtype.val hk₁
    rwa [hk', ← mul_assoc, hf_K₁ k₁.1.1 k₁.2, ← hf_T t.1 t.2, ← mul_assoc, ← hu]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let _ := hZ_norm q.out; let _ := actGx q.out
  let _ : Fintype (Gx q.out) := Fintype.ofFinite _
  have _ : Finite {p : Quotient (genDoubleCoset ι K₁ T) // π p = q} := Finite.of_equiv _ (eFib q).symm
  let _ : Fintype {p : Quotient (genDoubleCoset ι K₁ T) // π p = q} := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (Gx q.out) X)) := Fintype.ofFinite _
  have hfib_eq :
      (∑ p ∈ s₁.filter (fun p ↦ π p = q), (genStabCard ι K₁ Z T p.out : ℂ)⁻¹ * f p.out) =
      ∑ p : {p : Quotient (genDoubleCoset ι K₁ T) // π p = q},
        (genStabCard ι K₁ Z T p.1.out : ℂ)⁻¹ * f p.1.out := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun p : {p // π p = q} ↦ p.1 ∈ s₁)
      (Finset.filter_subset _ _) (fun p _ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h0 : f p.1.out = 0 := by by_contra hne; exact hp (hsupp₁.mem_toFinset.mpr hne)
        simp [h0])]
    refine (Finset.sum_nbij (fun p : {p // π p = q} ↦ p.1)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, p.2⟩)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hfib_eq, ← Fintype.sum_equiv (eFib q).symm _ _ fun _ ↦ rfl, tsum_fintype]
  have hf_orb (k₁ k₂ : X) (h : (MulAction.orbitRel (Gx q.out) X).r k₁ k₂) :
      f (q.out * k₁.out.1) = f (q.out * k₂.out.1) := by
    have heq : (eFib q).symm (Quotient.mk _ k₁) = (eFib q).symm (Quotient.mk _ k₂) :=
      congrArg (eFib q).symm (Quotient.sound h)
    exact hf_rel (Quotient.exact (congrArg Subtype.val heq))
  have hterm_orb (ω : Quotient (MulAction.orbitRel (Gx q.out) X)) :
      (genStabCard ι K₁ Z T ((eFib q).symm ω).1.out : ℂ)⁻¹ * f ((eFib q).symm ω).1.out =
      (genStabCard ι K₂ Z T q.out : ℂ)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k : X ↦ Quotient.mk (MulAction.orbitRel (Gx q.out) X) k = ω),
          f (q.out * k.out.1) := by
    let k := ω.out
    have hrel_out : (genDoubleCoset ι K₁ T).r (q.out * k.out.1) ((eFib q).symm ω).1.out := by
      have h1 : ((eFib q).symm ω).1 = Quotient.mk (genDoubleCoset ι K₁ T) (q.out * k.out.1) := by
        conv_lhs => rw [← Quotient.out_eq ω]
        dsimp only [eFib, k]; rfl
      exact Quotient.exact (h1.symm.trans (Quotient.out_eq _).symm)
    rw [← hf_rel hrel_out, ← genStabCard_eq_of_equiv ι K₁ Z T hZ_conj hrel_out]
    let S₁k := T ⊓ (K₁.map (MulAut.conj (q.out * k.out.1)).toMonoidHom).comap ι
    have hS1_le : S₁k ≤ S₂ q.out := fun s hs ↦ ⟨hs.1, by
      obtain ⟨v, hv, hvs⟩ := hs.2
      refine ⟨k.out.1 * v * k.out.1⁻¹, K₂.mul_mem (K₂.mul_mem k.out.2 (hK hv)) (K₂.inv_mem k.out.2), ?_⟩
      change q.out * (k.out.1 * v * k.out.1⁻¹) * q.out⁻¹ = ι s
      have h1 : (q.out * k.out.1) * v * (q.out * k.out.1)⁻¹ = ι s := hvs
      rw [← h1]; group⟩
    have hstab_equiv : (S₁k ⧸ Z.subgroupOf S₁k) ≃ MulAction.stabilizer (Gx q.out) k :=
      Equiv.ofBijective (Quotient.liftOn' · (fun s ↦
          ⟨QuotientGroup.mk ⟨s.1, hS1_le s.2⟩, by
            rw [MulAction.mem_stabilizer_iff, ← QuotientGroup.out_eq' k]
            apply QuotientGroup.eq.mpr
            change ((q.out⁻¹ * ι s.1 * q.out) * k.out.1)⁻¹ * k.out.1 ∈ K₁
            obtain ⟨v, hv, hvs⟩ := s.2.2
            have h1 : (q.out * k.out.1) * v * (q.out * k.out.1)⁻¹ = ι s.1 := hvs
            have h2 : ((q.out⁻¹ * ι s.1 * q.out) * k.out.1)⁻¹ * k.out.1 = v⁻¹ := by rw [← h1]; group
            rw [h2]; exact K₁.inv_mem hv⟩)
          fun a b hab ↦ Subtype.ext (QuotientGroup.eq.mpr
            (show (⟨a.1, hS1_le a.2⟩ : S₂ q.out)⁻¹ * ⟨b.1, hS1_le b.2⟩ ∈ Z.subgroupOf (S₂ q.out) from
              Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab))))
        ⟨fun a b h ↦ by
          induction a using Quotient.inductionOn' with | h s₁ =>
          induction b using Quotient.inductionOn' with | h s₂ =>
          have h' : (QuotientGroup.mk ⟨s₁.1, hS1_le s₁.2⟩ : Gx q.out) =
              QuotientGroup.mk ⟨s₂.1, hS1_le s₂.2⟩ := congrArg Subtype.val h
          have hm := QuotientGroup.eq.mp h'
          exact QuotientGroup.eq.mpr hm,
         fun ⟨g, hg⟩ ↦ by
          induction g using Quotient.inductionOn' with | h s =>
          rw [MulAction.mem_stabilizer_iff, ← QuotientGroup.out_eq' k] at hg
          have hg' : (QuotientGroup.mk ((⟨q.out⁻¹ * ι s.1 * q.out, hconj_K2 q.out s⟩ : K₂) * k.out) : X) =
              QuotientGroup.mk k.out := hg
          have hv : ((⟨q.out⁻¹ * ι s.1 * q.out, hconj_K2 q.out s⟩ : K₂) * k.out)⁻¹ * k.out ∈
              K₁.subgroupOf K₂ := QuotientGroup.eq.mp hg'
          have hv' : ((q.out⁻¹ * ι s.1 * q.out) * k.out.1)⁻¹ * k.out.1 ∈ K₁ := hv
          have hs1 : s.1 ∈ S₁k := ⟨s.2.1, (((q.out⁻¹ * ι s.1 * q.out) * k.out.1)⁻¹ * k.out.1)⁻¹,
            K₁.inv_mem hv', by change (q.out * k.out.1) * _ * (q.out * k.out.1)⁻¹ = ι s.1; group⟩
          exact ⟨QuotientGroup.mk ⟨s.1, hs1⟩, Subtype.ext rfl⟩⟩
    have hcard_S1 : genStabCard ι K₁ Z T (q.out * k.out.1) =
        Fintype.card (MulAction.stabilizer (Gx q.out) k) :=
      (Nat.card_congr hstab_equiv).trans Nat.card_eq_fintype_card
    have hcard_S2 : genStabCard ι K₂ Z T q.out = Fintype.card (Gx q.out) :=
      Nat.card_eq_fintype_card
    have horb_card : (Finset.univ.filter (fun k' : X ↦
        Quotient.mk (MulAction.orbitRel (Gx q.out) X) k' = ω)).card =
        Fintype.card (MulAction.orbit (Gx q.out) k) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun ⟨k', hk'⟩ ↦ ⟨k', MulAction.orbitRel_apply.mp
            (Quotient.exact (hk'.trans (Quotient.out_eq ω).symm))⟩
          invFun := fun ⟨k', hk'⟩ ↦ ⟨k', (Quotient.sound hk').trans (Quotient.out_eq ω)⟩
          left_inv _ := rfl
          right_inv _ := rfl }
    have hsum_fib : (∑ k' ∈ Finset.univ.filter (fun k' : X ↦
        Quotient.mk (MulAction.orbitRel (Gx q.out) X) k' = ω), f (q.out * k'.out.1)) =
        (Fintype.card (MulAction.orbit (Gx q.out) k) : ℂ) * f (q.out * k.out.1) := by
      rw [Finset.sum_congr rfl fun k' hk' ↦ hf_orb k' k (Quotient.exact
          ((Finset.mem_filter.mp hk').2.trans (Quotient.out_eq ω).symm)),
        Finset.sum_const, horb_card, nsmul_eq_mul]
    have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Gx q.out) k
    have hS1_ne : (Fintype.card (MulAction.stabilizer (Gx q.out) k) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hS2_ne : (Fintype.card (Gx q.out) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hsum_fib, hcard_S1, hcard_S2, ← mul_assoc]
    congr 1
    have hOS_c : (Fintype.card (MulAction.orbit (Gx q.out) k) : ℂ) *
        (Fintype.card (MulAction.stabilizer (Gx q.out) k) : ℂ) = (Fintype.card (Gx q.out) : ℂ) := by
      exact_mod_cast hOS
    field_simp [hS1_ne, hS2_ne]; linear_combination hOS_c.symm
  simp_rw [hterm_orb, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_fiberwise Finset.univ (Quotient.mk (MulAction.orbitRel (Gx q.out) X))
    (fun k : X ↦ f (q.out * k.out.1))

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
/-- Exact stabilizer cardinality scaling when enlarging the central unit subgroup `Z₁ ≤ Z₂`. -/
theorem genStabCard_center_relIndex {H A : Type*} [Group H] [Group A] (ι : H →* A)
    (K : Subgroup A) {Z₁ Z₂ : Subgroup H} (hZ12 : Z₁ ≤ Z₂) (T : Subgroup H)
    (hZ₂ : Z₂ ≤ T ⊓ K.comap ι) (hZ_comm : ∀ z ∈ Z₂, ∀ a : A, ι z * a = a * ι z)
    (x : A) :
    genStabCard ι K Z₁ T x =
      Z₁.relIndex Z₂ * genStabCard ι K Z₂ T x := by
  let S := T ⊓ (K.map (MulAut.conj x).toMonoidHom).comap ι
  have hZ2S : Z₂ ≤ S := fun z hz ↦ ⟨(hZ₂ hz).1, ι z, (hZ₂ hz).2, by
    change x * ι z * x⁻¹ = ι z; rw [← hZ_comm z hz x, mul_inv_cancel_right]⟩
  have hle : Z₁.subgroupOf S ≤ Z₂.subgroupOf S := fun s hs ↦ hZ12 hs
  have hmul := Subgroup.relIndex_mul_index hle
  have hrel : (Z₁.subgroupOf S).relIndex (Z₂.subgroupOf S) = Z₁.relIndex Z₂ := by
    let e : (↥(Z₂.subgroupOf S) ⧸ (Z₁.subgroupOf S).subgroupOf (Z₂.subgroupOf S)) ≃
        (Z₂ ⧸ Z₁.subgroupOf Z₂) :=
      { toFun := Quotient.map' (fun z ↦ ⟨z.1.1, z.2⟩) fun _ _ h ↦ by
          have h' := QuotientGroup.leftRel_apply.mp h
          exact QuotientGroup.leftRel_apply.mpr h'
        invFun := Quotient.map' (fun z ↦ ⟨⟨z.1, hZ2S z.2⟩, z.2⟩) fun _ _ h ↦ by
          have h' := QuotientGroup.leftRel_apply.mp h
          exact QuotientGroup.leftRel_apply.mpr h'
        left_inv q := by induction q using Quotient.inductionOn' with | h _ => rfl
        right_inv q := by induction q using Quotient.inductionOn' with | h _ => rfl }
    rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact Nat.card_congr e
  rw [hrel, Subgroup.index_eq_card, Subgroup.index_eq_card] at hmul
  exact hmul.symm

end Lib.HilbertGalois
