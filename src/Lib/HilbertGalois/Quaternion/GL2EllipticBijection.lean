module

public import Lib.HilbertGalois.Quaternion.GL2EllipticSign
import Lib.HilbertModularForms.Analytic.Components
import Lib.Speed

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma exists_decomp_of_sign_coset (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (ε : SignVec F) (q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) :
    ∃ (c : NarrowClassGroup F) (s : GL (Fin 2) F) (u : K1 𝔫), detSign s = ε ∧ diagEmb s * componentRep P c * u.1 = q.out := by
  obtain ⟨s₀, hs₀⟩ := detSign_surjective (F := F) ε
  obtain ⟨c, ⟨γ, hγ, u, hu, hdec⟩, -⟩ := exists_eq_mul_componentRep_mul P 𝔫 ((diagEmb s₀)⁻¹ * q.out)
  refine ⟨c, s₀ * γ, ⟨u, hu⟩, by rw [map_mul, hs₀, detSign_eq_one_iff.mpr hγ, mul_one], ?_⟩
  rw [map_mul, mul_assoc (diagEmb s₀), mul_assoc (diagEmb s₀), ← hdec]; group

def decompOf (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (p : SignVec F × (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫)) : NarrowClassGroup F × GL (Fin 2) F × K1 𝔫 :=
  let h := exists_decomp_of_sign_coset P 𝔫 p.1 p.2
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

lemma decompOf_spec (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (p : SignVec F × (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫)) :
    let d := decompOf P 𝔫 p; detSign d.2.1 = p.1 ∧ diagEmb d.2.1 * componentRep P d.1 * d.2.2.1 = p.2.out :=
  (exists_decomp_of_sign_coset P 𝔫 p.1 p.2).choose_spec.choose_spec.choose_spec

lemma decomp_unique (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {c₁ c₂ : NarrowClassGroup F} {s₁ s₂ : GL (Fin 2) F} {u₁ u₂ : K1 𝔫}
    (hs : detSign s₁ = detSign s₂)
    (hg : diagEmb s₁ * componentRep P c₁ * u₁.1 = diagEmb s₂ * componentRep P c₂ * u₂.1) :
    c₁ = c₂ ∧ s₁⁻¹ * s₂ ∈ Gamma P 𝔫 c₁ := by
  have hpos : s₁⁻¹ * s₂ ∈ GL2Plus F := detSign_eq_one_iff.mp (by rw [map_mul, map_inv, hs, inv_mul_cancel])
  have heq : componentRep P c₁ = diagEmb (s₁⁻¹ * s₂) * componentRep P c₂ * (u₂.1 * u₁.1⁻¹) := by
    simpa [map_mul, map_inv, mul_assoc] using congrArg (fun x ↦ (diagEmb s₁)⁻¹ * x * u₁.1⁻¹) hg
  have hc : c₁ = c₂ := (exists_eq_mul_componentRep_mul P 𝔫 (componentRep P c₁)).unique
    ⟨1, one_mem _, 1, one_mem _, by simp⟩ ⟨s₁⁻¹ * s₂, hpos, u₂.1 * u₁.1⁻¹, (K1 𝔫).mul_mem u₂.2 ((K1 𝔫).inv_mem u₁.2), heq⟩
  refine ⟨hc, hpos, u₁.1 * u₂.1⁻¹, (K1 𝔫).mul_mem u₁.2 ((K1 𝔫).inv_mem u₂.2), ?_⟩
  subst hc
  have h2 : componentRep P c₁ * (u₁.1 * u₂.1⁻¹) = diagEmb (s₁⁻¹ * s₂) * componentRep P c₁ := by
    conv_lhs => rw [heq]
    group
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
  rw [h2]; group

omit [NumberField.IsTotallyReal F] in
lemma orbit_out_rep (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (γ₁ : GL2Plus F)
    (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫))
    (ho : o = Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) (QuotientGroup.mk γ₁)) :
    ∃ (δ : Gamma P 𝔫 c) (a : GL (Fin 2) F), a ∈ gl2CenterUnitsIn 𝔫 ∧ o.out.out.1 = δ.1 * γ₁.1 * δ.1⁻¹ * a := by
  subst ho
  obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact
    (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) (QuotientGroup.mk γ₁))))
  induction q using QuotientGroup.induction_on with
  | H δ =>
    change (QuotientGroup.mk ⟨δ.1 * γ₁.1 * δ.1⁻¹, by
        rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp γ₁.2⟩ :
        GL2PlusQuot 𝔫) = _ at hq
    have hq' : (QuotientGroup.mk ⟨δ.1 * γ₁.1 * δ.1⁻¹, by
        rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp γ₁.2⟩ :
        GL2PlusQuot 𝔫) = QuotientGroup.mk (Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫))
        (QuotientGroup.mk γ₁)).out.out := by rw [QuotientGroup.out_eq']; exact hq
    obtain ⟨⟨a, ha⟩, haK⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq')
    refine ⟨δ, Matrix.GeneralLinearGroup.scalar (Fin 2) a, ⟨⟨a, rfl⟩, ha ▸ haK⟩, ?_⟩
    have h1 : (δ.1 * γ₁.1 * δ.1⁻¹)⁻¹ * (Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫))
        (QuotientGroup.mk γ₁)).out.out.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) a := ha.symm
    rw [← h1]; group

lemma stabilizer_PT_pair_card (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {γ₀ : GL (Fin 2) F} (hγ₀ : IsTotallyImaginaryElliptic γ₀)
    {c : NarrowClassGroup F} {s : GL (Fin 2) F} {u : K1 𝔫} {ε : SignVec F} {q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫}
    (_hs : detSign s = ε) (hq : diagEmb s * componentRep P c * u.1 = q.out) :
    Nat.card (MulAction.stabilizer (projGamma P 𝔫 c) (QuotientGroup.mk ⟨s⁻¹ * γ₀ * s,
        isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hγ₀ s)⟩ : GL2PlusQuot 𝔫)) =
      Nat.card (MulAction.stabilizer (PTGroup F 𝔫 γ₀) (ε, q)) := by
  have hmem_iff (δ : Gamma P 𝔫 c) : (QuotientGroup.mk δ : projGamma P 𝔫 c) ∈ MulAction.stabilizer (projGamma P 𝔫 c)
      (QuotientGroup.mk ⟨s⁻¹ * γ₀ * s, isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hγ₀ s)⟩ :
        GL2PlusQuot 𝔫) ↔ s * δ.1 * s⁻¹ ∈ gl2ProjCentralizer 𝔫 γ₀ := by
    rw [MulAction.mem_stabilizer_iff]
    change (QuotientGroup.mk ⟨δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹, _⟩ : GL2PlusQuot 𝔫) = _ ↔ _
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change (δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹)⁻¹ * (s⁻¹ * γ₀ * s) ∈ gl2CenterUnitsIn 𝔫 ↔
      (s * δ.1 * s⁻¹) * γ₀ * (s * δ.1 * s⁻¹)⁻¹ * γ₀⁻¹ ∈ gl2CenterUnitsIn 𝔫
    have hinv_mem : ((δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹)⁻¹ * (s⁻¹ * γ₀ * s) ∈ gl2CenterUnitsIn 𝔫) ↔
        ((δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹) * (s⁻¹ * γ₀ * s)⁻¹ ∈ gl2CenterUnitsIn 𝔫) := by
      have h1 : (δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹) * (s⁻¹ * γ₀ * s)⁻¹ =
          (δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹) * ((δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹)⁻¹ * (s⁻¹ * γ₀ * s))⁻¹ *
            (δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹)⁻¹ := by group
      have h2 : (δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹)⁻¹ * (s⁻¹ * γ₀ * s) =
          ((δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹)⁻¹ * ((δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹) * (s⁻¹ * γ₀ * s)⁻¹) *
            (δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹))⁻¹ := by group
      exact ⟨fun h ↦ h1 ▸ (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ ((gl2CenterUnitsIn 𝔫).inv_mem h) _,
        fun h ↦ h2 ▸ (gl2CenterUnitsIn 𝔫).inv_mem ((instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ h _)⟩
    rw [hinv_mem, show (s * δ.1 * s⁻¹) * γ₀ * (s * δ.1 * s⁻¹)⁻¹ * γ₀⁻¹ =
      s * (δ.1 * (s⁻¹ * γ₀ * s) * δ.1⁻¹ * (s⁻¹ * γ₀ * s)⁻¹) * s⁻¹ by group]
    exact ⟨fun h ↦ (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ h s,
      fun h ↦ by simpa [mul_assoc] using (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ h s⁻¹⟩
  have hstab_PT (t : gl2ProjCentralizer 𝔫 γ₀) : (QuotientGroup.mk t : PTGroup F 𝔫 γ₀) ∈
      MulAction.stabilizer (PTGroup F 𝔫 γ₀) (ε, q) ↔ s⁻¹ * t.1 * s ∈ Gamma P 𝔫 c := by
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]; constructor
    · rintro ⟨hε, hq'⟩
      have hdt : detSign t.1 = 1 := mul_right_cancel (b := ε) (by change detSign t.1 * ε = ε at hε; exact hε.trans (one_mul ε).symm)
      have hpos : s⁻¹ * t.1 * s ∈ GL2Plus F := detSign_eq_one_iff.mp (by rw [map_mul, map_mul, map_inv, hdt, mul_one, inv_mul_cancel])
      have hq'' : (diagEmb t.1 * q.out)⁻¹ * q.out ∈ K1 𝔫 := QuotientGroup.eq.mp (by
        have h1 : (QuotientGroup.mk t : PTGroup F 𝔫 γ₀) • QuotientGroup.mk (s := K1 𝔫) q.out = QuotientGroup.mk q.out := by
          simpa [QuotientGroup.out_eq'] using hq'
        exact h1)
      refine ⟨hpos, (componentRep P c)⁻¹ * diagEmb (s⁻¹ * t.1 * s) * componentRep P c, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
      rw [show (componentRep P c)⁻¹ * diagEmb (s⁻¹ * t.1 * s) * componentRep P c =
          u.1 * ((diagEmb t.1 * q.out)⁻¹ * q.out)⁻¹ * u.1⁻¹ by rw [← hq]; simp only [map_mul, map_inv]; group]
      exact (K1 𝔫).mul_mem ((K1 𝔫).mul_mem u.2 ((K1 𝔫).inv_mem hq'')) ((K1 𝔫).inv_mem u.2)
    · intro hδ
      have hdt : detSign t.1 = 1 := by
        have h1 := detSign_eq_one_iff.mpr hδ.1; rw [map_mul, map_mul, map_inv] at h1
        exact mul_left_cancel (a := (detSign s)⁻¹) (mul_right_cancel (b := detSign s) (by simpa [mul_assoc] using h1))
      refine ⟨by change detSign t.1 * ε = ε; rw [hdt, one_mul], ?_⟩
      obtain ⟨v, hv, hv_eq⟩ := hδ.2; have h1 : componentRep P c * v * (componentRep P c)⁻¹ = diagEmb (s⁻¹ * t.1 * s) := hv_eq
      have ht_eq : diagEmb t.1 = diagEmb s * componentRep P c * v * (componentRep P c)⁻¹ * (diagEmb s)⁻¹ := by
        rw [show diagEmb t.1 = diagEmb s * diagEmb (s⁻¹ * t.1 * s) * (diagEmb s)⁻¹ by simp only [map_mul, map_inv]; group, ← h1]; group
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      change QuotientGroup.mk (diagEmb t.1 * q.out) = QuotientGroup.mk q.out
      exact QuotientGroup.eq.mpr (by
        rw [show (diagEmb t.1 * q.out)⁻¹ * q.out = u.1⁻¹ * v⁻¹ * u.1 by rw [← hq, ht_eq]; group]
        exact (K1 𝔫).mul_mem ((K1 𝔫).mul_mem ((K1 𝔫).inv_mem u.2) ((K1 𝔫).inv_mem hv)) u.2)
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨QuotientGroup.mk ⟨s * x.1.out.1 * s⁻¹, (hmem_iff _).mp (by rw [QuotientGroup.out_eq']; exact x.2)⟩,
        (hstab_PT _).mpr (by simp [mul_assoc])⟩
      invFun := fun x ↦ ⟨QuotientGroup.mk ⟨s⁻¹ * x.1.out.1 * s, (hstab_PT _).mp (by rw [QuotientGroup.out_eq']; exact x.2)⟩,
        (hmem_iff _).mpr (by simp [mul_assoc])⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only; conv_rhs => rw [← QuotientGroup.out_eq' x.1]
        apply QuotientGroup.eq.mpr; refine Subgroup.mem_subgroupOf.mpr ?_
        have hmem := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq'
          (QuotientGroup.mk ⟨s * x.1.out.1 * s⁻¹, (hmem_iff _).mp (by rw [QuotientGroup.out_eq']; exact x.2)⟩ :
            PTGroup F 𝔫 γ₀)))
        change (s⁻¹ * (QuotientGroup.mk ⟨s * x.1.out.1 * s⁻¹, _⟩ : PTGroup F 𝔫 γ₀).out.1 * s)⁻¹ * x.1.out.1 ∈ gl2CenterUnitsIn 𝔫
        rw [show (s⁻¹ * (QuotientGroup.mk ⟨s * x.1.out.1 * s⁻¹, _⟩ : PTGroup F 𝔫 γ₀).out.1 * s)⁻¹ * x.1.out.1 =
          s⁻¹ * ((QuotientGroup.mk ⟨s * x.1.out.1 * s⁻¹, _⟩ : PTGroup F 𝔫 γ₀).out.1⁻¹ * (s * x.1.out.1 * s⁻¹)) * s by group]
        exact (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ hmem s⁻¹
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only; conv_rhs => rw [← QuotientGroup.out_eq' x.1]
        apply QuotientGroup.eq.mpr; refine Subgroup.mem_subgroupOf.mpr ?_
        have hmem := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq'
          (QuotientGroup.mk ⟨s⁻¹ * x.1.out.1 * s, (hstab_PT _).mp (by rw [QuotientGroup.out_eq']; exact x.2)⟩ :
            projGamma P 𝔫 c)))
        change (s * (QuotientGroup.mk ⟨s⁻¹ * x.1.out.1 * s, _⟩ : projGamma P 𝔫 c).out.1 * s⁻¹)⁻¹ * x.1.out.1 ∈ gl2CenterUnitsIn 𝔫
        rw [show (s * (QuotientGroup.mk ⟨s⁻¹ * x.1.out.1 * s, _⟩ : projGamma P 𝔫 c).out.1 * s⁻¹)⁻¹ * x.1.out.1 =
          s * ((QuotientGroup.mk ⟨s⁻¹ * x.1.out.1 * s, _⟩ : projGamma P 𝔫 c).out.1⁻¹ * (s⁻¹ * x.1.out.1 * s)) * s⁻¹ by group]
        exact (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ hmem s }

abbrev EllTarget (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)) : Type _ :=
  Σ c : NarrowClassGroup F, {o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫) //
    ConjClasses.mk (QuotientGroup.mk o.out.out.1 : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = c'}

omit [NumberField.IsTotallyReal F] in
lemma ellTarget_snd_eq {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)} {a b : EllTarget P 𝔫 c'}
    (hab : a = b) (h : a.1 = b.1) : h ▸ a.2.1 = b.2.1 := by
  subst hab; rfl

omit [NumberField.IsTotallyReal F] in
def ellMkOrb (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)}
    (hc' : IsTotallyImaginaryElliptic c'.out.out)
    (c : NarrowClassGroup F) (s : GL (Fin 2) F) : EllTarget P 𝔫 c' :=
  let γ₁ : GL2Plus F := ⟨s⁻¹ * c'.out.out * s,
    isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hc' s)⟩
  let o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫) :=
    Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) (QuotientGroup.mk γ₁)
  ⟨c, ⟨o, by
    obtain ⟨δ, a, ha, ho_eq⟩ := orbit_out_rep P 𝔫 c γ₁ o rfl
    have hmk : (QuotientGroup.mk o.out.out.1 : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) =
        QuotientGroup.mk (δ.1 * s⁻¹) * QuotientGroup.mk c'.out.out * (QuotientGroup.mk (δ.1 * s⁻¹))⁻¹ := by
      rw [ho_eq, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr ha, mul_one,
        ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1; simp [γ₁]; group
    rw [hmk]; exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨_, rfl⟩).symm).trans
      (by rw [QuotientGroup.out_eq']; exact c'.out_eq')⟩⟩

lemma ellMkOrb_eq (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)}
    (hc' : IsTotallyImaginaryElliptic c'.out.out)
    (c : NarrowClassGroup F) (s₁ s₂ : GL (Fin 2) F) (hδ : s₁⁻¹ * s₂ ∈ Gamma P 𝔫 c) :
    ellMkOrb P 𝔫 hc' c s₁ = ellMkOrb P 𝔫 hc' c s₂ := by
  dsimp only [ellMkOrb]; congr 1; apply Subtype.ext; apply Quotient.sound
  refine ⟨QuotientGroup.mk ⟨s₁⁻¹ * s₂, hδ⟩, ?_⟩
  change (QuotientGroup.mk ⟨(s₁⁻¹ * s₂) * (s₂⁻¹ * c'.out.out * s₂) * (s₁⁻¹ * s₂)⁻¹, _⟩ : GL2PlusQuot 𝔫) =
    QuotientGroup.mk ⟨s₁⁻¹ * c'.out.out * s₁, _⟩
  congr 1; apply Subtype.ext; simp; group

def ellOrbΦ₀ (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)}
    (hc' : IsTotallyImaginaryElliptic c'.out.out)
    (p : SignVec F × (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫)) : EllTarget P 𝔫 c' :=
  ellMkOrb P 𝔫 hc' (decompOf P 𝔫 p).1 (decompOf P 𝔫 p).2.1

lemma ellOrbΦ₀_inv (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)}
    (hc' : IsTotallyImaginaryElliptic c'.out.out)
    (t : PTGroup F 𝔫 c'.out.out) (p : SignVec F × (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫)) :
    ellOrbΦ₀ P 𝔫 hc' (t • p) = ellOrbΦ₀ P 𝔫 hc' p := by
  rcases p with ⟨ε, q⟩
  induction t using QuotientGroup.induction_on with
  | H t =>
    have h1 := decompOf_spec P 𝔫 (ε, q)
    have h2 := decompOf_spec P 𝔫 ((QuotientGroup.mk t : PTGroup F 𝔫 c'.out.out) • (ε, q))
    rcases hd1 : decompOf P 𝔫 (ε, q) with ⟨c₁, s₁, u₁⟩
    rcases hd2 : decompOf P 𝔫 ((QuotientGroup.mk t : PTGroup F 𝔫 c'.out.out) • (ε, q)) with ⟨c₂, s₂, u₂⟩
    rw [hd1] at h1; rw [hd2] at h2; dsimp only at h1 h2
    obtain ⟨hs₁, hq₁⟩ := h1; obtain ⟨hs₂, hq₂⟩ := h2
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (diagEmb t.1 * q.out)
    have hqt_out : ((QuotientGroup.mk t : PTGroup F 𝔫 c'.out.out) • q).out =
        diagEmb (t.1 * s₁) * componentRep P c₁ * (u₁ * k₀).1 := by
      have hmk : (QuotientGroup.mk t : PTGroup F 𝔫 c'.out.out) • q = QuotientGroup.mk (diagEmb t.1 * q.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      change _ = diagEmb (t.1 * s₁) * componentRep P c₁ * (u₁.1 * k₀.1)
      rw [hmk, hk₀, ← hq₁, map_mul]; group
    have hs_eq : detSign (t.1 * s₁) = detSign s₂ := by
      have hsm : ((QuotientGroup.mk t : PTGroup F 𝔫 c'.out.out) • (ε, q)).1 = detSign t.1 * ε := rfl
      rw [map_mul, hs₁, hs₂, hsm]
    obtain ⟨hc, hδ⟩ := decomp_unique P 𝔫 hs_eq (hqt_out.symm.trans hq₂.symm)
    dsimp only [ellOrbΦ₀]; rw [hd1, hd2]; dsimp only
    subst hc
    refine Eq.trans (ellMkOrb_eq P 𝔫 hc' c₁ (t.1 * s₁) s₂ hδ).symm ?_
    dsimp only [ellMkOrb]; congr 1; apply Subtype.ext
    obtain ⟨⟨α, hα⟩, haK⟩ := (gl2ProjCentralizer 𝔫 c'.out.out).inv_mem t.2
    have hconj : (t.1 * s₁)⁻¹ * c'.out.out * (t.1 * s₁) =
        (s₁⁻¹ * c'.out.out * s₁) * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
      have h1' : t.1⁻¹ * c'.out.out * t.1 * c'.out.out⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
        simpa using hα.symm
      have hc1 : Matrix.GeneralLinearGroup.scalar (Fin 2) α * c'.out.out =
          c'.out.out * Matrix.GeneralLinearGroup.scalar (Fin 2) α :=
        Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
      have hcs : Matrix.GeneralLinearGroup.scalar (Fin 2) α * s₁ = s₁ * Matrix.GeneralLinearGroup.scalar (Fin 2) α :=
        Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
      calc (t.1 * s₁)⁻¹ * c'.out.out * (t.1 * s₁)
          = s₁⁻¹ * (t.1⁻¹ * c'.out.out * t.1) * s₁ := by group
        _ = s₁⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * c'.out.out) * s₁ := by
          rw [show t.1⁻¹ * c'.out.out * t.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α * c'.out.out by
            rw [← h1']; group]
        _ = s₁⁻¹ * (c'.out.out * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * s₁ := by rw [hc1]
        _ = s₁⁻¹ * c'.out.out * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * s₁) := by group
        _ = (s₁⁻¹ * c'.out.out * s₁) * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by rw [hcs]; group
    apply Quotient.sound; refine ⟨1, ?_⟩; dsimp only; rw [one_smul]; apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    change (s₁⁻¹ * c'.out.out * s₁)⁻¹ * ((t.1 * s₁)⁻¹ * c'.out.out * (t.1 * s₁)) ∈ gl2CenterUnitsIn 𝔫
    rw [hconj, inv_mul_cancel_left]; exact ⟨⟨α, rfl⟩, hα ▸ haK⟩

def ellOrbEquiv (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)}
    (hc' : IsTotallyImaginaryElliptic c'.out.out) :
    MulAction.orbitRel.Quotient (PTGroup F 𝔫 c'.out.out) (SignVec F × (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫)) ≃
      EllTarget P 𝔫 c' :=
  Equiv.ofBijective (Quotient.lift (ellOrbΦ₀ P 𝔫 hc') fun _ b ⟨t, ht⟩ ↦
      ht ▸ ellOrbΦ₀_inv P 𝔫 hc' t b) (by
    let PT := PTGroup F 𝔫 c'.out.out
    let γ₀ := c'.out.out
    refine ⟨fun o₁ o₂ h ↦ ?_, fun ⟨c, ⟨o, ho⟩⟩ ↦ ?_⟩
    · induction o₁ using Quotient.inductionOn with
      | h p₁ => induction o₂ using Quotient.inductionOn with
        | h p₂ =>
          have h1 := decompOf_spec P 𝔫 p₁; have h2 := decompOf_spec P 𝔫 p₂
          rcases hd1 : decompOf P 𝔫 p₁ with ⟨c₁, s₁, u₁⟩; rcases hd2 : decompOf P 𝔫 p₂ with ⟨c₂, s₂, u₂⟩
          rw [hd1] at h1; rw [hd2] at h2; dsimp only at h1 h2
          obtain ⟨hs₁, hq₁⟩ := h1; obtain ⟨hs₂, hq₂⟩ := h2
          have h' : ellMkOrb P 𝔫 hc' c₁ s₁ = ellMkOrb P 𝔫 hc' c₂ s₂ := by
            simpa [ellOrbΦ₀, hd1, hd2] using h
          have hc : c₁ = c₂ := congrArg Sigma.fst h'
          have horb : hc ▸ (ellMkOrb P 𝔫 hc' c₁ s₁).2.1 = (ellMkOrb P 𝔫 hc' c₂ s₂).2.1 :=
            ellTarget_snd_eq h' hc
          subst hc
          dsimp only [ellMkOrb] at horb
          obtain ⟨qδ, hqδ⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact horb.symm)
          induction qδ using QuotientGroup.induction_on with
          | H δ =>
            change (QuotientGroup.mk ⟨δ.1 * (s₁⁻¹ * γ₀ * s₁) * δ.1⁻¹, _⟩ : GL2PlusQuot 𝔫) =
              QuotientGroup.mk ⟨s₂⁻¹ * γ₀ * s₂,
                isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hc' s₂)⟩ at hqδ
            have hcent := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hqδ)
            let t₀ : GL (Fin 2) F := s₂ * δ.1 * s₁⁻¹
            have ht₀ : t₀ ∈ gl2ProjCentralizer 𝔫 γ₀ := by
              have h1 : γ₀⁻¹ * t₀ * γ₀ * t₀⁻¹ ∈ gl2CenterUnitsIn 𝔫 := by
                rw [show γ₀⁻¹ * t₀ * γ₀ * t₀⁻¹ = s₂ * ((δ.1 * (s₁⁻¹ * γ₀ * s₁) * δ.1⁻¹)⁻¹ * (s₂⁻¹ * γ₀ * s₂))⁻¹ * s₂⁻¹ by
                  dsimp [t₀]; group]
                exact (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ ((gl2CenterUnitsIn 𝔫).inv_mem hcent) _
              change t₀ * γ₀ * t₀⁻¹ * γ₀⁻¹ ∈ gl2CenterUnitsIn 𝔫
              rw [show t₀ * γ₀ * t₀⁻¹ * γ₀⁻¹ = γ₀ * (γ₀⁻¹ * t₀ * γ₀ * t₀⁻¹) * γ₀⁻¹ by group]
              exact (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _ h1 _
            apply Quotient.sound; refine ⟨QuotientGroup.mk ⟨t₀⁻¹, (gl2ProjCentralizer 𝔫 γ₀).inv_mem ht₀⟩, Prod.ext ?_ ?_⟩
            · change detSign t₀⁻¹ * p₂.1 = p₁.1
              rw [map_inv, show detSign t₀ = detSign s₂ * (detSign s₁)⁻¹ by
                dsimp [t₀]; rw [map_mul, map_mul, map_inv, detSign_eq_one_iff.mpr δ.2.1, mul_one], ← hs₁, ← hs₂]; group
            · change (QuotientGroup.mk ⟨t₀⁻¹, (gl2ProjCentralizer 𝔫 γ₀).inv_mem ht₀⟩ : PT) • p₂.2 = p₁.2
              rw [← QuotientGroup.out_eq' p₂.2, ← QuotientGroup.out_eq' p₁.2]
              change QuotientGroup.mk (diagEmb t₀⁻¹ * p₂.2.out) = QuotientGroup.mk p₁.2.out
              apply QuotientGroup.eq.mpr; obtain ⟨v, hv, hv_eq⟩ := δ.2.2
              have hv_eq' : componentRep P c₁ * v * (componentRep P c₁)⁻¹ = diagEmb δ.1 := hv_eq
              rw [← hq₁, ← hq₂, show diagEmb t₀⁻¹ = diagEmb s₁ * (diagEmb δ.1)⁻¹ * (diagEmb s₂)⁻¹ by
                  simp only [t₀, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc],
                ← hv_eq', show (diagEmb s₁ * (componentRep P c₁ * v * (componentRep P c₁)⁻¹)⁻¹ * (diagEmb s₂)⁻¹ *
                  (diagEmb s₂ * componentRep P c₁ * u₂.1))⁻¹ * (diagEmb s₁ * componentRep P c₁ * u₁.1) = u₂.1⁻¹ * v * u₁.1 by group]
              exact (K1 𝔫).mul_mem ((K1 𝔫).mul_mem ((K1 𝔫).inv_mem u₂.2) hv) u₁.2
    · obtain ⟨sh, hsh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (ho.trans c'.out_eq'.symm))
      obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective sh
      have hs_eq : (QuotientGroup.mk (s⁻¹ * γ₀ * s) : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = QuotientGroup.mk o.out.out.1 := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, QuotientGroup.out_eq', ← hsh]; group
      let q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 := QuotientGroup.mk (diagEmb s * componentRep P c)
      refine ⟨Quotient.mk _ (detSign s, q), ?_⟩
      have h1 := decompOf_spec P 𝔫 (detSign s, q)
      rcases hd1 : decompOf P 𝔫 (detSign s, q) with ⟨c₁, s₁, u₁⟩
      rw [hd1] at h1; dsimp only at h1; obtain ⟨hs₁, hq₁⟩ := h1
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (diagEmb s * componentRep P c)
      obtain ⟨hc, hδ⟩ := decomp_unique P 𝔫 hs₁.symm (hq₁.trans hk₀).symm
      rw [Quotient.lift_mk]; dsimp only [ellOrbΦ₀]; rw [hd1]; dsimp only
      change ellMkOrb P 𝔫 hc' c₁ s₁ = ⟨c, ⟨o, ho⟩⟩
      subst hc
      refine Eq.trans (ellMkOrb_eq P 𝔫 hc' c s s₁ hδ).symm ?_
      dsimp only [ellMkOrb]; congr 1; apply Subtype.ext; dsimp only
      rw [← Quotient.out_eq o]; apply Quotient.sound; refine ⟨1, ?_⟩
      dsimp only; rw [one_smul, ← QuotientGroup.out_eq' o.out]
      exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp hs_eq.symm)))

lemma ellOrbEquiv_out (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)}
    (hc' : IsTotallyImaginaryElliptic c'.out.out)
    (o_X : MulAction.orbitRel.Quotient (PTGroup F 𝔫 c'.out.out) (SignVec F × (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫))) :
    ellOrbEquiv P 𝔫 hc' o_X = ellOrbΦ₀ P 𝔫 hc' o_X.out := by
  conv_lhs => rw [← Quotient.out_eq o_X]
  rfl

omit [NumberField.IsTotallyReal F] in
def ellDoubleCosetEquiv (𝔫 : (Ideal (𝓞 F))⁰) (γ₀ : GL (Fin 2) F) :
    MulAction.orbitRel.Quotient (PTGroup F 𝔫 γ₀) (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) ≃
      Quotient (gl2EllDoubleCosetSetoid 𝔫 γ₀) :=
  Equiv.ofBijective (Quotient.lift (fun q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 ↦
        Quotient.mk (gl2EllDoubleCosetSetoid 𝔫 γ₀) q.out)
      fun q₁ q₂ ⟨t, ht⟩ ↦ by
        induction t using QuotientGroup.induction_on with
        | H t =>
          obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (diagEmb t.1 * q₂.out)
          have hq : q₁ = QuotientGroup.mk (diagEmb t.1 * q₂.out) := by
            rw [← ht]; conv_lhs => rw [← QuotientGroup.out_eq' q₂]
            rfl
          have hres : Quotient.mk (gl2EllDoubleCosetSetoid 𝔫 γ₀) q₂.out =
              Quotient.mk (gl2EllDoubleCosetSetoid 𝔫 γ₀) q₁.out :=
            Quotient.sound ⟨t, k₀, by rw [hq, hk₀]⟩
          exact hres.symm)
    ⟨fun o₁ o₂ h ↦ Quotient.inductionOn₂ o₁ o₂ (fun q₁ q₂ h ↦ by
        obtain ⟨t, u, hu⟩ := Quotient.exact h
        exact Quotient.sound ⟨QuotientGroup.mk ⟨t.1⁻¹, (gl2ProjCentralizer 𝔫 γ₀).inv_mem t.2⟩, by
          conv_lhs => rw [← QuotientGroup.out_eq' q₂]
          rw [← QuotientGroup.out_eq' q₁]
          change QuotientGroup.mk (diagEmb t.1⁻¹ * q₂.out) = QuotientGroup.mk q₁.out
          exact QuotientGroup.eq.mpr (by
            rw [hu, show (diagEmb t.1⁻¹ * (diagEmb t.1 * q₁.out * u.1))⁻¹ * q₁.out = u.1⁻¹ by
              simp only [map_inv]; group]
            exact (K1 𝔫).inv_mem u.2)⟩) h,
      fun q_dc ↦ Quotient.inductionOn q_dc fun g ↦ ⟨Quotient.mk _ (QuotientGroup.mk g), Quotient.sound (by
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) g
        exact ⟨1, k₀⁻¹, by simp [hk₀]⟩)⟩⟩


end Lib.HilbertGalois
