module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP04Aux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP03
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
  WithZeroTopology
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCS

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Local Haar-weighted twisted-to-ordinary orbital matching at a **split** place `v = w₁ w₂`. -/
theorem local_twisted_orbital_split (v : New.FinPlace F)
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_open : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (hK_comp : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))))
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₁ : (∀ u ∈ K_v, ∀ g, φ₁ (u * g) = φ₁ g) ∧ (∀ u ∈ K_v, ∀ g, φ₁ (g * u) = φ₁ g) ∧
      Set.Finite {q : GL (Fin 2) (New.LocField v) ⧸ K_v | φ₁ q.out ≠ 0})
    (hφ₂ : (∀ u ∈ K_v, ∀ g, φ₂ (u * g) = φ₂ g) ∧ (∀ u ∈ K_v, ∀ g, φ₂ (g * u) = φ₂ g) ∧
      Set.Finite {q : GL (Fin 2) (New.LocField v) ⧸ K_v | φ₂ q.out ≠ 0})
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    (hreg : ((γ₁ * γ₂ : GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
      4 * ((γ₁ * γ₂).det : New.LocField v)) :
    let Z_split : Subgroup (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) :=
      { carrier := {p | p.1 * γ₁ * p.2⁻¹ = γ₁ ∧ p.2 * γ₂ * p.1⁻¹ = γ₂}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦
          ⟨by calc a.1 * b.1 * γ₁ * (a.2 * b.2)⁻¹ = a.1 * (b.1 * γ₁ * b.2⁻¹) * a.2⁻¹ := by group
                _ = a.1 * γ₁ * a.2⁻¹ := by rw [hb.1]
                _ = γ₁ := ha.1,
           by calc a.2 * b.2 * γ₂ * (a.1 * b.1)⁻¹ = a.2 * (b.2 * γ₂ * b.1⁻¹) * a.1⁻¹ := by group
                _ = a.2 * γ₂ * a.1⁻¹ := by rw [hb.2]
                _ = γ₂ := ha.2⟩
        inv_mem' := fun {a} ha ↦
          ⟨by calc a.1⁻¹ * γ₁ * (a.2⁻¹)⁻¹ = a.1⁻¹ * (a.1 * γ₁ * a.2⁻¹) * a.2 := by rw [inv_inv, ha.1]
                _ = γ₁ := by group,
           by calc a.2⁻¹ * γ₂ * (a.1⁻¹)⁻¹ = a.2⁻¹ * (a.2 * γ₂ * a.1⁻¹) * a.1 := by rw [inv_inv, ha.2]
                _ = γ₂ := by group⟩ }
    let Z_prod : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {γ₁ * γ₂}
    ∑' q : DoubleCoset.Quotient (Z_split : Set _) (K_v.prod K_v : Set _),
      commensIndex (maxCompactSubgroup Z_split)
        (Z_split ⊓ (K_v.prod K_v).map (MulAut.conj q.out).toMonoidHom) *
      (φ₁ (q.out.1⁻¹ * γ₁ * q.out.2) * φ₂ (q.out.2⁻¹ * γ₂ * q.out.1)) =
    ∑' q : DoubleCoset.Quotient (Z_prod : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_prod)
        (Z_prod ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_v,
        φ₁ r.out * φ₂ (r.out⁻¹ * (q.out⁻¹ * (γ₁ * γ₂) * q.out))) := by
  extract_lets Z_split Z_prod
  let _ := ‹Algebra F New.Ω›
  let G := GL (Fin 2) (New.LocField v)
  let δ := γ₁ * γ₂
  let K_split := K_v.prod K_v
  let π : G × G →* G := MonoidHom.fst G G
  let ι : G →* G × G := MonoidHom.prod (MonoidHom.id G) (MulAut.conj γ₁⁻¹).toMonoidHom
  have hπZ : ∀ p ∈ Z_split, π p ∈ Z_prod ∧ ι (π p) = p :=
    fun _ hp ↦ splitOrb_pi_mem F γ₁ γ₂ hp
  have hιZ : ∀ t ∈ Z_prod, ι t ∈ Z_split ∧ π (ι t) = t :=
    fun _ ht ↦ ⟨splitOrb_iota_mem F γ₁ γ₂ ht, rfl⟩
  let H₁ := splitOrbH₁ F K_v γ₁ γ₂
  let H₂ := splitOrbH₂ F K_v γ₁ γ₂
  have hH₁_cpt (g₁ : G) : IsCompact ((H₁ g₁ : Subgroup G) : Set G) :=
    splitOrb_H1_compact F K_v hK_comp γ₁ γ₂ g₁
  have hcomm_split (g₁ g₂ : G) :
      commensIndex (maxCompactSubgroup Z_split)
          (Z_split ⊓ K_split.map (MulAut.conj (g₁, g₂)).toMonoidHom) =
        commensIndex (maxCompactSubgroup Z_prod) (H₁ g₁) *
          (Nat.card (H₁ g₁ ⧸ (H₂ g₁ (g₁⁻¹ * γ₁ * g₂)).subgroupOf (H₁ g₁)) : ℂ) :=
    splitOrb_commensIndex_eq F K_v hK_comp γ₁ γ₂ g₁ g₂
  let lhsVal (p : G × G) : ℂ :=
    commensIndex (maxCompactSubgroup Z_split) (Z_split ⊓ K_split.map (MulAut.conj p).toMonoidHom) *
      (φ₁ (p.1⁻¹ * γ₁ * p.2) * φ₂ (p.2⁻¹ * γ₂ * p.1))
  have hlhsVal_eq : ∀ a b : G × G,
      DoubleCoset.mk Z_split K_split a = DoubleCoset.mk Z_split K_split b → lhsVal a = lhsVal b :=
    fun a b hab ↦ splitOrb_lhsVal_eq F K_v φ₁ φ₂ ⟨hφ₁.1, hφ₁.2.1⟩ ⟨hφ₂.1, hφ₂.2.1⟩ γ₁ γ₂ a b hab
  -- Action of H₁ g₁ on G ⧸ K_v
  let instAct (g₁ : G) : MulAction (H₁ g₁) (G ⧸ K_v) := splitOrbInstAct F K_v γ₁ γ₂ g₁
  have horbit_card (g₁ : G) (r : G ⧸ K_v) :
      Nat.card (@MulAction.orbit (H₁ g₁) (G ⧸ K_v) (instAct g₁).toSMul r) =
        Nat.card (H₁ g₁ ⧸ (H₂ g₁ r.out).subgroupOf (H₁ g₁)) :=
    splitOrb_orbit_card F K_v γ₁ γ₂ g₁ r
  have horbit_fin (g₁ : G) (r : G ⧸ K_v) :
      (@MulAction.orbit (H₁ g₁) (G ⧸ K_v) (instAct g₁).toSMul r).Finite :=
    splitOrb_orbit_finite F K_v hK_open hK_comp γ₁ γ₂ g₁ r
  -- Bijection e_dc
  let OrbitQ (g₁ : G) := SplitOrbitQ F K_v γ₁ γ₂ g₁
  let toOrb : DoubleCoset.Quotient (Z_split : Set (G × G)) (K_split : Set (G × G)) →
      Σ q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G), OrbitQ q.out := fun q' ↦
    let q := DoubleCoset.mk Z_prod K_v q'.out.1
    let ex := DoubleCoset.eq.mp (DoubleCoset.out_eq' (H := Z_prod) (K := K_v) q)
    let p₁ := ex.choose
    let g₂' := (γ₁⁻¹ * p₁⁻¹ * γ₁) * q'.out.2
    ⟨q, Quotient.mk'' (QuotientGroup.mk (q.out⁻¹ * γ₁ * g₂'))⟩
  let ofOrb : (Σ q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G), OrbitQ q.out) →
      DoubleCoset.Quotient (Z_split : Set (G × G)) (K_split : Set (G × G)) := fun ⟨q, ω⟩ ↦
    DoubleCoset.mk Z_split K_split (q.out, γ₁⁻¹ * q.out * ω.out.out)
  have htoOrb_eq (q' : DoubleCoset.Quotient (Z_split : Set (G × G)) (K_split : Set (G × G))) :
      let ex := DoubleCoset.eq.mp (DoubleCoset.out_eq' (H := Z_prod) (K := K_v) (DoubleCoset.mk Z_prod K_v q'.out.1))
      let p₁ := ex.choose
      DoubleCoset.mk Z_split K_split ((DoubleCoset.mk Z_prod K_v q'.out.1).out, (γ₁⁻¹ * p₁⁻¹ * γ₁) * q'.out.2) = q' := by
    intro ex p₁
    obtain ⟨hp₁, u₁, hu₁, hq_eq⟩ := ex.choose_spec
    have h_eq : ((DoubleCoset.mk Z_prod K_v q'.out.1).out, (γ₁⁻¹ * p₁⁻¹ * γ₁) * q'.out.2) =
        ι p₁⁻¹ * q'.out * (u₁⁻¹, 1) := by
      refine Prod.ext ?_ ?_
      · change _ = p₁⁻¹ * q'.out.1 * u₁⁻¹
        conv_rhs => rw [hq_eq]
        dsimp [p₁]; group
      · change _ = (γ₁⁻¹ * p₁⁻¹ * γ₁) * q'.out.2 * 1; group
    conv_rhs => rw [← DoubleCoset.out_eq' (H := Z_split) (K := K_split) q']
    refine ((DoubleCoset.eq (H := Z_split) (K := K_split)).mpr ?_).symm
    exact ⟨ι p₁⁻¹, (hιZ p₁⁻¹ (Z_prod.inv_mem hp₁)).1, (u₁⁻¹, 1),
      ⟨K_v.inv_mem hu₁, K_v.one_mem⟩, h_eq⟩
  let e_dc : DoubleCoset.Quotient (Z_split : Set (G × G)) (K_split : Set (G × G)) ≃
      Σ q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G), OrbitQ q.out :=
    { toFun := toOrb
      invFun := ofOrb
      left_inv := fun q' ↦ by
        let q := DoubleCoset.mk Z_prod K_v q'.out.1
        let ex := DoubleCoset.eq.mp (DoubleCoset.out_eq' (H := Z_prod) (K := K_v) q)
        let p₁ := ex.choose
        let g₂' := (γ₁⁻¹ * p₁⁻¹ * γ₁) * q'.out.2
        let r₀ : G ⧸ K_v := QuotientGroup.mk (q.out⁻¹ * γ₁ * g₂')
        let ω : OrbitQ q.out := Quotient.mk'' r₀
        have horb : @MulAction.orbitRel (H₁ q.out) (G ⧸ K_v) _ (instAct q.out) ω.out r₀ :=
          Quotient.exact (Quotient.out_eq' ω)
        obtain ⟨h, hh⟩ := horb
        have hmul_r : (q.out⁻¹ * h.1 * q.out) • r₀ = ω.out := hh
        have hmk_eq : (QuotientGroup.mk (q.out⁻¹ * h.1 * γ₁ * g₂') : G ⧸ K_v) =
            QuotientGroup.mk ω.out.out := by
          rw [QuotientGroup.out_eq' ω.out, ← hmul_r]
          change (QuotientGroup.mk (q.out⁻¹ * h.1 * γ₁ * g₂') : G ⧸ K_v) =
            QuotientGroup.mk ((q.out⁻¹ * h.1 * q.out) * (q.out⁻¹ * γ₁ * g₂'))
          congr 1; group
        let u₂ := ω.out.out⁻¹ * (q.out⁻¹ * h.1 * γ₁ * g₂')
        have hu₂ : u₂ ∈ K_v := QuotientGroup.eq.mp hmk_eq.symm
        have hu₂' : ω.out.out = q.out⁻¹ * h.1 * γ₁ * g₂' * u₂⁻¹ := by
          dsimp [u₂]; group
        obtain ⟨u₁, hu₁, hu₁_eq⟩ := h.2.2
        change q.out * u₁ * q.out⁻¹ = h.1 at hu₁_eq
        have h_eq : (q.out, γ₁⁻¹ * q.out * ω.out.out) = ι h.1 * (q.out, g₂') * (u₁⁻¹, u₂⁻¹) := by
          refine Prod.ext ?_ ?_
          · change q.out = h.1 * q.out * u₁⁻¹; rw [← hu₁_eq]; group
          · change γ₁⁻¹ * q.out * ω.out.out = (γ₁⁻¹ * h.1 * γ₁) * g₂' * u₂⁻¹; rw [hu₂']; group
        change ofOrb (toOrb q') = q'
        calc ofOrb (toOrb q') = DoubleCoset.mk Z_split K_split (ι h.1 * (q.out, g₂') * (u₁⁻¹, u₂⁻¹)) := by
              simp only [ofOrb, toOrb]; rw [h_eq]
          _ = DoubleCoset.mk Z_split K_split (q.out, g₂') := by
              refine ((DoubleCoset.eq (H := Z_split) (K := K_split)).mpr ?_).symm
              exact ⟨ι h.1, (hιZ h.1 h.2.1).1, (u₁⁻¹, u₂⁻¹), ⟨K_v.inv_mem hu₁, K_v.inv_mem hu₂⟩, rfl⟩
          _ = q' := htoOrb_eq q'
      right_inv := fun ⟨q, ω⟩ ↦ by
        let q' := ofOrb ⟨q, ω⟩
        let q₀ := DoubleCoset.mk Z_prod K_v q'.out.1
        have hq_eq : q₀ = q := by
          obtain ⟨p, hp, u, hu, hqp⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (H := Z_split) (K := K_split) q').symm
          have h1 : q'.out.1 = p.1 * q.out * u.1 := congrArg Prod.fst hqp
          change DoubleCoset.mk Z_prod K_v q'.out.1 = q
          rw [h1]
          have heq : DoubleCoset.mk Z_prod K_v q.out = DoubleCoset.mk Z_prod K_v (p.1 * q.out * u.1) :=
            (DoubleCoset.eq (H := Z_prod) (K := K_v)).mpr ⟨p.1, (hπZ p hp).1, u.1, hu.1, rfl⟩
          exact heq.symm.trans (DoubleCoset.out_eq' (H := Z_prod) (K := K_v) q)
        have hpair : DoubleCoset.mk Z_split K_split (q₀.out,
            (γ₁⁻¹ * (DoubleCoset.eq.mp (DoubleCoset.out_eq' (H := Z_prod) (K := K_v) q₀)).choose⁻¹ * γ₁) * q'.out.2) =
            DoubleCoset.mk Z_split K_split (q.out, γ₁⁻¹ * q.out * ω.out.out) := by
          exact htoOrb_eq q'
        obtain ⟨p, hp, u, hu, hpu⟩ := DoubleCoset.eq.mp hpair
        have h1 : q.out = p.1 * q₀.out * u.1 := congrArg Prod.fst hpu
        have h2 : γ₁⁻¹ * q.out * ω.out.out = p.2 *
            ((γ₁⁻¹ * (DoubleCoset.eq.mp (DoubleCoset.out_eq' (H := Z_prod) (K := K_v) q₀)).choose⁻¹ * γ₁) * q'.out.2) * u.2 :=
          congrArg Prod.snd hpu
        let g₂' := (γ₁⁻¹ * (DoubleCoset.eq.mp (DoubleCoset.out_eq' (H := Z_prod) (K := K_v) q₀)).choose⁻¹ * γ₁) * q'.out.2
        have hHEq : ∀ (q₁ : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G))
            (_ : q₁ = q) (r : G ⧸ K_v),
            (∃ h : H₁ q₁.out, (instAct q₁.out).smul h r = ω.out) →
            HEq (Quotient.mk'' r : OrbitQ q₁.out) ω := by
          rintro q₁ rfl r ⟨h, hh⟩
          refine heq_of_eq ?_
          rw [← Quotient.out_eq' ω]
          exact (@Quotient.sound _ (@MulAction.orbitRel (H₁ q₁.out) (G ⧸ K_v) _ (instAct q₁.out))
            ω.out r ⟨h, hh⟩).symm
        refine Sigma.ext hq_eq (hHEq q₀ hq_eq _ ?_)
        have hp1_mem : p.1 ∈ H₁ q₀.out := by
          refine ⟨(hπZ p hp).1, ⟨u.1⁻¹, K_v.inv_mem hu.1, ?_⟩⟩
          have hqout_eq : q₀.out = q.out := congrArg Quotient.out hq_eq
          change q₀.out * u.1⁻¹ * q₀.out⁻¹ = p.1
          calc q₀.out * u.1⁻¹ * q₀.out⁻¹ = (p.1 * q₀.out * u.1) * u.1⁻¹ * q₀.out⁻¹ := by rw [← h1, hqout_eq]
            _ = p.1 := by group
        refine ⟨⟨p.1, hp1_mem⟩, ?_⟩
        change (q₀.out⁻¹ * p.1 * q₀.out) • QuotientGroup.mk (q₀.out⁻¹ * γ₁ * g₂') = ω.out
        conv_rhs => rw [← QuotientGroup.out_eq' ω.out]
        change QuotientGroup.mk ((q₀.out⁻¹ * p.1 * q₀.out) * (q₀.out⁻¹ * γ₁ * g₂')) = QuotientGroup.mk ω.out.out
        rw [QuotientGroup.eq]
        have hp2 : p.2 = γ₁⁻¹ * p.1 * γ₁ := by
          have := congrArg Prod.snd (hπZ p hp).2
          dsimp [π, ι] at this
          exact this.symm
        have hconj : ((q₀.out⁻¹ * p.1 * q₀.out) * (q₀.out⁻¹ * γ₁ * g₂'))⁻¹ * ω.out.out = u.2 := by
          have hqout_eq : q₀.out = q.out := congrArg Quotient.out hq_eq
          have h2' : γ₁⁻¹ * q₀.out * ω.out.out = (γ₁⁻¹ * p.1 * γ₁) * g₂' * u.2 := by
            rw [hqout_eq, ← hp2]; exact h2
          calc ((q₀.out⁻¹ * p.1 * q₀.out) * (q₀.out⁻¹ * γ₁ * g₂'))⁻¹ * ω.out.out
              = g₂'⁻¹ * (γ₁⁻¹ * p.1⁻¹ * γ₁) * (γ₁⁻¹ * q₀.out * ω.out.out) := by group
            _ = g₂'⁻¹ * (γ₁⁻¹ * p.1⁻¹ * γ₁) * ((γ₁⁻¹ * p.1 * γ₁) * g₂' * u.2) := by rw [h2']
            _ = u.2 := by group
        exact hconj ▸ hu.2 }
  -- Inner integrand f_q and orbit invariance
  let f_q (g₁ : G) (r : G ⧸ K_v) : ℂ := φ₁ r.out * φ₂ (r.out⁻¹ * (g₁⁻¹ * δ * g₁))
  have hfq_coset (g₁ x : G) : f_q g₁ (QuotientGroup.mk x) = φ₁ x * φ₂ (x⁻¹ * (g₁⁻¹ * δ * g₁)) := by
    have hk : (QuotientGroup.mk x : G ⧸ K_v).out⁻¹ * x ∈ K_v :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x))
    let u := ((QuotientGroup.mk x : G ⧸ K_v).out⁻¹ * x)⁻¹
    have hu : u ∈ K_v := K_v.inv_mem hk
    have hout : (QuotientGroup.mk x : G ⧸ K_v).out = x * u := by
      simp only [u]; group
    simp only [f_q, hout, mul_inv_rev]
    rw [hφ₁.2.1 _ hu, mul_assoc, hφ₂.1 _ (K_v.inv_mem hu)]
  have hfq_orbit (g₁ : G) (h : H₁ g₁) (r : G ⧸ K_v) :
      f_q g₁ ((instAct g₁).smul h r) = f_q g₁ r := by
    obtain ⟨u, hu, hu_eq⟩ := h.2.2
    change g₁ * u * g₁⁻¹ = h.1 at hu_eq
    have hu' : g₁⁻¹ * h.1 * g₁ = u := by rw [← hu_eq]; group
    have hr : (instAct g₁).smul h r = QuotientGroup.mk (u * r.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' r]
      change QuotientGroup.mk (g₁⁻¹ * h.1 * g₁ * r.out) = QuotientGroup.mk (u * r.out)
      rw [hu']
    rw [hr, hfq_coset]
    have hcomm_h : h.1⁻¹ * δ = δ * h.1⁻¹ :=
      (Subgroup.mem_centralizer_iff.mp (Z_prod.inv_mem h.2.1) δ rfl).symm
    have hconj_eq : (u * r.out)⁻¹ * (g₁⁻¹ * δ * g₁) = r.out⁻¹ * (g₁⁻¹ * δ * g₁) * u⁻¹ := by
      calc (u * r.out)⁻¹ * (g₁⁻¹ * δ * g₁) = r.out⁻¹ * (g₁⁻¹ * (h.1⁻¹ * δ) * g₁) := by
            rw [← hu']; group
        _ = r.out⁻¹ * (g₁⁻¹ * (δ * h.1⁻¹) * g₁) := by rw [hcomm_h]
        _ = r.out⁻¹ * (g₁⁻¹ * δ * g₁) * u⁻¹ := by rw [← hu']; group
    rw [hconj_eq, hφ₁.1 _ hu, hφ₂.2.1 _ (K_v.inv_mem hu)]
  -- Finiteness of support on both sides
  let S₁ : Set (G ⧸ K_v) := {r | φ₁ r.out ≠ 0}
  let S₂ : Set (G ⧸ K_v) := {s | φ₂ s.out ≠ 0}
  let C : Set G := ⋃ r ∈ S₁, ⋃ s ∈ S₂, (fun u : G ↦ r.out * s.out * u) '' (K_v : Set G)
  have hC : IsCompact C := hφ₁.2.2.isCompact_biUnion fun r _ ↦
    hφ₂.2.2.isCompact_biUnion fun s _ ↦
      hK_comp.image (continuous_const.mul continuous_id)
  have hfq_supp : ∀ (q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G)) r,
      f_q q.out r ≠ 0 → q.out⁻¹ * δ * q.out ∈ C := by
    intro q r hne
    have h1 : φ₁ r.out ≠ 0 := left_ne_zero_of_mul hne
    have h2 : φ₂ (r.out⁻¹ * (q.out⁻¹ * δ * q.out)) ≠ 0 := right_ne_zero_of_mul hne
    let x := r.out⁻¹ * (q.out⁻¹ * δ * q.out)
    let s : G ⧸ K_v := QuotientGroup.mk x
    have hk : s.out⁻¹ * x ∈ K_v := QuotientGroup.eq.mp (QuotientGroup.out_eq' s)
    have hx_eq : x = s.out * (s.out⁻¹ * x) := by group
    have hs : φ₂ s.out ≠ 0 := by
      rw [← hφ₂.2.1 _ hk, ← hx_eq]; exact h2
    refine Set.mem_iUnion₂.mpr ⟨r, h1, Set.mem_iUnion₂.mpr ⟨s, hs, s.out⁻¹ * x, hk, ?_⟩⟩
    change r.out * s.out * (s.out⁻¹ * x) = q.out⁻¹ * δ * q.out
    simp only [x]; group
  have hQ_fin : Set.Finite {q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G) |
      q.out⁻¹ * δ * q.out ∈ C} :=
    regular_doubleCoset_finite F v K_v hK_open δ hreg C hC
  let pairFn : (Σ q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G), OrbitQ q.out) → ℂ :=
    fun x ↦ commensIndex (maxCompactSubgroup Z_prod) (H₁ x.1.out) *
      ((Nat.card (@MulAction.orbit (H₁ x.1.out) (G ⧸ K_v) (instAct x.1.out).toSMul x.2.out) : ℂ) *
        f_q x.1.out x.2.out)
  have hpair_eq (x : Σ q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G), OrbitQ q.out) :
      lhsVal (e_dc.symm x).out = pairFn x := by
    rcases x with ⟨q, ω⟩
    have hdc : DoubleCoset.mk Z_split K_split (e_dc.symm ⟨q, ω⟩).out =
        DoubleCoset.mk Z_split K_split (q.out, γ₁⁻¹ * q.out * ω.out.out) :=
      DoubleCoset.out_eq' (H := Z_split) (K := K_split) (ofOrb ⟨q, ω⟩)
    rw [hlhsVal_eq _ _ hdc]
    simp only [lhsVal, pairFn, hcomm_split, horbit_card, f_q]
    have h1 : q.out⁻¹ * γ₁ * (γ₁⁻¹ * q.out * ω.out.out) = ω.out.out := by group
    have h2 : (γ₁⁻¹ * q.out * ω.out.out)⁻¹ * γ₂ * q.out = ω.out.out⁻¹ * (q.out⁻¹ * δ * q.out) := by
      simp only [δ]; group
    rw [h1, h2, mul_assoc]
  have hpair_supp : (Function.support pairFn).Finite := by
    let B := Set.sigma {q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G) |
      q.out⁻¹ * δ * q.out ∈ C} fun q ↦ (Quotient.mk'' '' S₁ : Set (OrbitQ q.out))
    have hB_fin : B.Finite := hQ_fin.sigma fun q _ ↦ hφ₁.2.2.image Quotient.mk''
    refine hB_fin.subset ?_
    rintro ⟨q, ω⟩ hne
    have hfq0 : f_q q.out ω.out ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    refine ⟨hfq_supp q ω.out hfq0, ω.out, left_ne_zero_of_mul hfq0, Quotient.out_eq' ω⟩
  have hpair_summable : Summable pairFn := summable_of_hasFiniteSupport hpair_supp
  -- Compute inner sum per double coset q
  have hinner_gen (g₁ : G) :
      (∑' ω : OrbitQ g₁,
        (Nat.card (@MulAction.orbit (H₁ g₁) (G ⧸ K_v) (instAct g₁).toSMul ω.out) : ℂ) * f_q g₁ ω.out) =
      ∑' r : G ⧸ K_v, f_q g₁ r := by
    have hfib_summable : Summable (f_q g₁) :=
      summable_of_hasFiniteSupport (hφ₁.2.2.subset fun r hr ↦ left_ne_zero_of_mul hr)
    let fib (ω : OrbitQ g₁) := {r : G ⧸ K_v // (Quotient.mk'' r : OrbitQ g₁) = ω}
    let e_fib : (Σ ω : OrbitQ g₁, fib ω) ≃ G ⧸ K_v :=
      Equiv.sigmaFiberEquiv (Quotient.mk'' : G ⧸ K_v → OrbitQ g₁)
    have hsig : Summable (fun c : Σ ω : OrbitQ g₁, fib ω ↦ f_q g₁ (e_fib c)) :=
      hfib_summable.comp_injective e_fib.injective
    have hsum_eq : ∑' r : G ⧸ K_v, f_q g₁ r =
        ∑' ω : OrbitQ g₁, ∑' r : fib ω, f_q g₁ r.1 :=
      (e_fib.tsum_eq _).symm.trans (hsig.tsum_sigma' fun ω ↦
        hsig.comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    rw [hsum_eq]; refine tsum_congr fun ω ↦ ?_
    let fibEquiv : fib ω ≃
        @MulAction.orbit (H₁ g₁) (G ⧸ K_v) (instAct g₁).toSMul ω.out :=
      { toFun := fun ⟨r, hr⟩ ↦ ⟨r, Quotient.exact (hr.trans (Quotient.out_eq' ω).symm)⟩
        invFun := fun ⟨r, hr⟩ ↦ ⟨r, (Quotient.sound hr).trans (Quotient.out_eq' ω)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hconst : ∀ r : fib ω, f_q g₁ r.1 = f_q g₁ ω.out := by
      rintro ⟨r, hr⟩
      obtain ⟨h, hh⟩ := Quotient.exact (hr.trans (Quotient.out_eq' ω).symm)
      exact (congrArg (f_q g₁) hh).symm.trans (hfq_orbit g₁ h ω.out)
    have hfin_orb : Finite ↑(@MulAction.orbit (H₁ g₁) (G ⧸ K_v) (instAct g₁).toSMul ω.out) :=
      (horbit_fin g₁ ω.out).to_subtype
    have hfin_fib : Finite (fib ω) := @Finite.of_equiv _ _ hfin_orb fibEquiv.symm
    let _ : Fintype (fib ω) := @Fintype.ofFinite (fib ω) hfin_fib
    rw [tsum_congr hconst, tsum_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Nat.card_congr fibEquiv]
  have h1 : ∑' q' : DoubleCoset.Quotient (Z_split : Set (G × G)) (K_split : Set (G × G)), lhsVal q'.out =
      ∑' x : (Σ q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G), OrbitQ q.out),
        lhsVal (e_dc.symm x).out := (e_dc.symm.tsum_eq (fun q' ↦ lhsVal q'.out)).symm
  have h2 : ∑' x : (Σ q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G), OrbitQ q.out),
      lhsVal (e_dc.symm x).out = ∑' x, pairFn x := tsum_congr hpair_eq
  have h3 : ∑' x, pairFn x =
      ∑' q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G), ∑' ω : OrbitQ q.out, pairFn ⟨q, ω⟩ :=
    hpair_summable.tsum_sigma' fun q ↦
      hpair_summable.comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have h4 : (∑' q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G),
        ∑' ω : OrbitQ q.out, pairFn ⟨q, ω⟩) =
      ∑' q : DoubleCoset.Quotient (Z_prod : Set G) (K_v : Set G),
        commensIndex (maxCompactSubgroup Z_prod) (H₁ q.out) * ∑' r : G ⧸ K_v, f_q q.out r := by
    refine tsum_congr fun q ↦ ?_
    have hfib_sum : Summable (fun ω : OrbitQ q.out ↦
        (Nat.card (@MulAction.orbit (H₁ q.out) (G ⧸ K_v) (instAct q.out).toSMul ω.out) : ℂ) *
          f_q q.out ω.out) := by
      have hfib0 : Summable (f_q q.out) :=
        summable_of_hasFiniteSupport (hφ₁.2.2.subset fun r hr ↦ left_ne_zero_of_mul hr)
      exact summable_of_hasFiniteSupport ((hφ₁.2.2.image Quotient.mk'').subset fun ω hne ↦
        ⟨ω.out, left_ne_zero_of_mul (right_ne_zero_of_mul hne), Quotient.out_eq' ω⟩)
    rw [← hinner_gen q.out, ← hfib_sum.tsum_mul_left]
  exact h1.trans (h2.trans (h3.trans h4))

end Lib.HilbertGalois.QBCS
