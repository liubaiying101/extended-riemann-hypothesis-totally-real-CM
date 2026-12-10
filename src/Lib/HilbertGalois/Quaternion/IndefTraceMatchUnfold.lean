module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma unfold_proj_orbital_sum {H A : Type*} [Group H] [Group A] (ι : H →* A) (K : Subgroup A)
    (Z P T : Subgroup H) (hZT : Z ≤ T) (hTP : T ≤ P) (hZ_conj : ∀ p ∈ P, ∀ z ∈ Z, p * z * p⁻¹ ∈ Z)
    (hfin_PT : Finite (P ⧸ T.subgroupOf P))
    (hfin_T : ∀ g : A, Finite (↥(T ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι) ⧸
      Z.subgroupOf (T ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι)))
    (f : A → ℂ) (hf_inv : ∀ g₁ g₂, (genDoubleCoset ι K P).r g₁ g₂ → f g₁ = f g₂)
    (hsupp : Set.Finite {q : Quotient (genDoubleCoset ι K P) | f q.out ≠ 0}) :
    (Nat.card (P ⧸ T.subgroupOf P) : ℂ) * ∑' q : Quotient (genDoubleCoset ι K P),
        (genStabCard ι K Z P q.out : ℂ)⁻¹ * f q.out =
      ∑' r : Quotient (genDoubleCoset ι K T), (genStabCard ι K Z T r.out : ℂ)⁻¹ * f r.out := by
  classical
  have hsupp_T := (proj_doubleCoset_finite_iff ι K P T hTP hfin_PT f hf_inv).mp hsupp
  let π : Quotient (genDoubleCoset ι K T) → Quotient (genDoubleCoset ι K P) :=
    Quotient.map' id fun _ _ ⟨t, u, h⟩ ↦ ⟨⟨t.1, hTP t.2⟩, u, h⟩
  have hπ_mk (r) : π r = Quotient.mk (genDoubleCoset ι K P) r.out := congrArg π (Quotient.out_eq r).symm
  have hπ_val (r) : f r.out = f (π r).out :=
    hf_inv _ _ (Quotient.exact ((hπ_mk r).symm.trans (Quotient.out_eq (π r)).symm))
  have hfib_sum (q) (hq : q ∈ hsupp.toFinset) :
      ∑ r ∈ hsupp_T.toFinset with π r = q, (genStabCard ι K Z T r.out : ℂ)⁻¹ * f r.out =
        (Nat.card (P ⧸ T.subgroupOf P) : ℂ) * ((genStabCard ι K Z P q.out : ℂ)⁻¹ * f q.out) := by
    let x := q.out
    let S_P := P ⊓ (K.map (MulAut.conj x).toMonoidHom).comap ι
    let S_T := T ⊓ (K.map (MulAut.conj x).toMonoidHom).comap ι
    have : (Z.subgroupOf S_P).Normal := ⟨fun {n} hn g ↦ hZ_conj g.1 g.2.1 n.1 hn⟩
    let G_x := S_P ⧸ Z.subgroupOf S_P; let X := P ⧸ T.subgroupOf P
    have hfin_Gx : Finite G_x := by
      let i_SP : S_P →* P := Subgroup.inclusion inf_le_left
      have hfin1 : Finite (S_P ⧸ S_T.subgroupOf S_P) :=
        Finite.of_injective (Quotient.map' i_SP fun a b h ↦ QuotientGroup.leftRel_apply.mpr (by
          have h' : a⁻¹ * b ∈ S_T.subgroupOf S_P := QuotientGroup.leftRel_apply.mp h
          change (i_SP a)⁻¹ * i_SP b ∈ T.subgroupOf P; exact h'.1)) fun a b h ↦ by
        induction a using Quotient.inductionOn' with | h s₁ =>
        induction b using Quotient.inductionOn' with | h s₂ =>
        have h1 := QuotientGroup.eq.mp (show (QuotientGroup.mk (i_SP s₁) : X) = QuotientGroup.mk (i_SP s₂) from h)
        exact QuotientGroup.eq.mpr ⟨h1, (S_P.mul_mem (S_P.inv_mem s₁.2) s₂.2).2⟩
      have _ := hfin_T x
      let toB : G_x → S_P ⧸ S_T.subgroupOf S_P := Quotient.map' id fun a b h ↦
        QuotientGroup.leftRel_apply.mpr (by
          have h' : a⁻¹ * b ∈ Z.subgroupOf S_P := QuotientGroup.leftRel_apply.mp h
          exact ⟨hZT h', (a⁻¹ * b).2.2⟩)
      let f_inj : G_x → (S_P ⧸ S_T.subgroupOf S_P) × (S_T ⧸ Z.subgroupOf S_T) := fun g ↦
        let qB := toB g
        let hd : qB.out⁻¹ * g.out ∈ S_T.subgroupOf S_P := QuotientGroup.eq.mp
          (show (QuotientGroup.mk qB.out : S_P ⧸ S_T.subgroupOf S_P) = QuotientGroup.mk g.out from
            (QuotientGroup.out_eq' qB).trans (congrArg toB (QuotientGroup.out_eq' g)).symm)
        (qB, QuotientGroup.mk ⟨_, hd⟩)
      refine Finite.of_injective f_inj fun a b h ↦ ?_
      have hqB := congrArg Prod.fst h; dsimp only [f_inj] at hqB
      have hp2 := congrArg Prod.snd h; dsimp only [f_inj] at hp2
      have hZ := QuotientGroup.eq.mp hp2
      change (((toB a).out⁻¹ * a.out).1)⁻¹ * ((toB b).out⁻¹ * b.out).1 ∈ Z at hZ
      rw [hqB] at hZ; rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
      change (a.out⁻¹ * b.out).1 ∈ Z; simpa [mul_assoc] using hZ
    let _ := Fintype.ofFinite G_x; let _ := Fintype.ofFinite X
    let _ : MulAction G_x X :=
      { smul g x₀ := Quotient.liftOn' g (fun s ↦ Quotient.liftOn' x₀ (fun p ↦ QuotientGroup.mk (⟨s.1, s.2.1⟩ * p))
          fun p₁ p₂ hp ↦ QuotientGroup.eq.mpr (by
            have hp' : p₁⁻¹ * p₂ ∈ T.subgroupOf P := QuotientGroup.leftRel_apply.mp hp
            change (⟨s.1, s.2.1⟩ * p₁)⁻¹ * (⟨s.1, s.2.1⟩ * p₂) ∈ T.subgroupOf P
            simpa [Subgroup.mem_subgroupOf, mul_assoc] using hp'))
          (fun s₁ s₂ h ↦ by induction x₀ using Quotient.inductionOn' with | h p =>
            have hs' : s₁⁻¹ * s₂ ∈ Z.subgroupOf S_P := QuotientGroup.leftRel_apply.mp h
            apply QuotientGroup.eq.mpr
            change (⟨s₁.1, s₁.2.1⟩ * p)⁻¹ * (⟨s₂.1, s₂.2.1⟩ * p) ∈ T.subgroupOf P
            simpa [Subgroup.mem_subgroupOf, mul_assoc] using hZT (hZ_conj p.1⁻¹ (P.inv_mem p.2) _ hs'))
        one_smul x₀ := by induction x₀ using Quotient.inductionOn' with | h p =>
          change QuotientGroup.mk ((1 : P) * p) = QuotientGroup.mk p; simp
        mul_smul g₁ g₂ x₀ := by
          induction g₁ using Quotient.inductionOn' with | h s₁ =>
          induction g₂ using Quotient.inductionOn' with | h s₂ =>
          induction x₀ using Quotient.inductionOn' with | h p =>
          change QuotientGroup.mk (⟨(s₁ * s₂).1, _⟩ * p) = QuotientGroup.mk (⟨s₁.1, _⟩ * (⟨s₂.1, _⟩ * p))
          congr 1; ext1; simp [mul_assoc] }
    let eOrb : Quotient (MulAction.orbitRel G_x X) ≃ {r : Quotient (genDoubleCoset ι K T) // π r = q} :=
      Equiv.ofBijective (fun o ↦ Quotient.liftOn' o (fun x₀ ↦
          ⟨Quotient.liftOn' x₀ (fun p ↦ Quotient.mk (genDoubleCoset ι K T) (ι p⁻¹.1 * x))
            fun p₁ p₂ hp ↦ Quotient.sound (s := genDoubleCoset ι K T) (by
              have hp' : p₁⁻¹ * p₂ ∈ T.subgroupOf P := QuotientGroup.leftRel_apply.mp hp
              exact ⟨⟨(p₁⁻¹ * p₂).1⁻¹, T.inv_mem hp'⟩, 1, by simp [map_inv, map_mul, mul_assoc]⟩),
           (by induction x₀ using Quotient.inductionOn' with | h p =>
            exact (Quotient.sound (s := genDoubleCoset ι K P) ⟨p⁻¹, 1, by simp [x]⟩).symm.trans (Quotient.out_eq q))⟩)
          fun x₁ x₂ ⟨g, hg⟩ ↦ Subtype.ext (by
            subst hg
            induction g using Quotient.inductionOn' with | h s =>
            induction x₂ using Quotient.inductionOn' with | h p₂ =>
            obtain ⟨u, hu, hus⟩ := s.2.2
            have hus' : ι s.1 = x * u * x⁻¹ := by simpa [MulAut.conj_apply] using hus.symm
            exact (Quotient.sound (s := genDoubleCoset ι K T) ⟨1, ⟨u⁻¹, K.inv_mem hu⟩, by
              change ι (⟨s.1, s.2.1⟩ * p₂)⁻¹.1 * x = ι 1 * (ι p₂⁻¹.1 * x) * u⁻¹
              simp only [Subgroup.coe_inv, Subgroup.coe_mul, map_inv, map_mul, map_one, one_mul, mul_inv_rev]
              rw [hus']; group⟩).symm))
        ⟨fun o₁ o₂ h ↦ by
          induction o₁ using Quotient.inductionOn' with | h x₁ =>
          induction o₂ using Quotient.inductionOn' with | h x₂ =>
          induction x₁ using Quotient.inductionOn' with | h p₁ =>
          induction x₂ using Quotient.inductionOn' with | h p₂ =>
          obtain ⟨t, u, htu⟩ := Quotient.exact (congrArg Subtype.val h)
          have hs : p₁.1 * t.1⁻¹ * p₂⁻¹.1 ∈ S_P :=
            ⟨P.mul_mem (P.mul_mem p₁.2 (hTP (T.inv_mem t.2))) (P.inv_mem p₂.2),
             ⟨u.1, u.2, by
              have htu' : ι t.1⁻¹ * ι p₂⁻¹.1 * x = ι p₁⁻¹.1 * x * u.1 := by rw [mul_assoc, htu, map_inv]; group
              rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
                show x * u.1 * x⁻¹ = (ι p₁⁻¹.1)⁻¹ * (ι p₁⁻¹.1 * x * u.1) * x⁻¹ by group, ← htu']
              simp [map_mul, map_inv]; group⟩⟩
          exact Quotient.sound ⟨QuotientGroup.mk ⟨_, hs⟩, QuotientGroup.eq.mpr
            (by change (⟨p₁.1 * t.1⁻¹ * p₂⁻¹.1, hs.1⟩ * p₂)⁻¹ * p₁ ∈ T.subgroupOf P
                simp [Subgroup.mem_subgroupOf, mul_assoc])⟩,
         fun ⟨r, hr⟩ ↦ by
          obtain ⟨p, u, hp⟩ := Quotient.exact ((Quotient.out_eq q).trans (hr.symm.trans (hπ_mk r)))
          exact ⟨Quotient.mk _ (QuotientGroup.mk p⁻¹), Subtype.ext (by
            change Quotient.mk (genDoubleCoset ι K T) (ι (p⁻¹)⁻¹.1 * x) = r
            rw [inv_inv, ← show r.out * u⁻¹.1 = ι p.1 * x by dsimp [x]; rw [hp]; group]
            exact (Quotient.sound (s := genDoubleCoset ι K T) ⟨1, u⁻¹, by simp⟩).symm.trans (Quotient.out_eq r))⟩⟩
    have hstab_eq (o : Quotient (MulAction.orbitRel G_x X)) :
        genStabCard ι K Z T (eOrb o).1.out = Fintype.card (MulAction.stabilizer G_x o.out) := by
      obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep o.out
      rw [← genStabCard_eq_of_equiv ι K Z T (fun t ht z hz ↦ hZ_conj t (hTP ht) z hz)
        (Quotient.exact ((show (eOrb o).1 = _ from by rw [← Quotient.out_eq o, ← hp₀]; rfl).symm.trans
          (Quotient.out_eq _).symm))]
      let S_T' := T ⊓ (K.map (MulAut.conj (ι p₀⁻¹.1 * x)).toMonoidHom).comap ι
      have hconj_mem {s' : H} (hs' : s' ∈ S_T') : p₀.1 * s' * p₀⁻¹.1 ∈ S_P :=
        ⟨P.mul_mem (P.mul_mem p₀.2 (hTP hs'.1)) (P.inv_mem p₀.2), by
          obtain ⟨k, hk, hks⟩ := hs'.2
          exact ⟨k, hk, by
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hks ⊢
            rw [map_mul, map_mul, ← hks, Subgroup.coe_inv, map_inv]; group⟩⟩
      let eStab : (S_T' ⧸ Z.subgroupOf S_T') ≃ MulAction.stabilizer G_x o.out :=
        Equiv.ofBijective (Quotient.liftOn' · (fun s' ↦
            ⟨QuotientGroup.mk ⟨p₀.1 * s'.1 * p₀⁻¹.1, hconj_mem s'.2⟩, by
              rw [MulAction.mem_stabilizer_iff, ← hp₀]; apply QuotientGroup.eq.mpr
              change (⟨p₀.1 * s'.1 * p₀⁻¹.1, _⟩ * p₀)⁻¹ * p₀ ∈ T.subgroupOf P
              simpa [Subgroup.mem_subgroupOf, mul_assoc] using T.inv_mem s'.2.1⟩)
            fun a b hab ↦ Subtype.ext (QuotientGroup.eq.mpr (by
              have hab' : a⁻¹ * b ∈ Z.subgroupOf S_T' := QuotientGroup.leftRel_apply.mp hab
              change ((⟨p₀.1 * a.1 * p₀⁻¹.1, hconj_mem a.2⟩ : S_P)⁻¹ *
                (⟨p₀.1 * b.1 * p₀⁻¹.1, hconj_mem b.2⟩ : S_P)).1 ∈ Z
              simpa [mul_assoc] using hZ_conj p₀.1 p₀.2 _ hab')))
          ⟨fun a b h ↦ by
            induction a using Quotient.inductionOn' with | h s₁ =>
            induction b using Quotient.inductionOn' with | h s₂ =>
            have h1 : (⟨p₀.1 * s₁.1 * p₀⁻¹.1, hconj_mem s₁.2⟩ : S_P)⁻¹ *
                ⟨p₀.1 * s₂.1 * p₀⁻¹.1, hconj_mem s₂.2⟩ ∈ Z.subgroupOf S_P :=
              QuotientGroup.eq.mp (show (QuotientGroup.mk ⟨p₀.1 * s₁.1 * p₀⁻¹.1, hconj_mem s₁.2⟩ : G_x) =
                QuotientGroup.mk ⟨p₀.1 * s₂.1 * p₀⁻¹.1, hconj_mem s₂.2⟩ from congrArg Subtype.val h)
            exact QuotientGroup.eq.mpr (by
              simpa [Subgroup.mem_subgroupOf, mul_assoc] using hZ_conj p₀.1⁻¹ (P.inv_mem p₀.2) _
                (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using h1 : p₀.1 * (s₁.1⁻¹ * s₂.1) * p₀.1⁻¹ ∈ Z)),
           fun ⟨g, hg⟩ ↦ by
            induction g using Quotient.inductionOn' with | h y =>
            rw [MulAction.mem_stabilizer_iff, ← hp₀] at hg
            obtain ⟨k, hk, hky⟩ := y.2.2
            have hyT : p₀⁻¹ * (⟨y.1, y.2.1⟩ * p₀) ∈ T.subgroupOf P :=
              QuotientGroup.leftRel_apply.mp (Quotient.exact (s := QuotientGroup.leftRel (T.subgroupOf P)) hg.symm)
            exact ⟨QuotientGroup.mk ⟨_, ⟨by simpa [Subgroup.mem_subgroupOf, mul_assoc] using hyT, k, hk, by
              simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hky ⊢
              rw [map_mul, map_mul, ← hky, Subgroup.coe_inv, map_inv]; group⟩⟩,
              Subtype.ext (QuotientGroup.eq.mpr (by simp [mul_assoc]))⟩⟩
      exact (Nat.card_congr eStab).trans Nat.card_eq_fintype_card
    have horb_sum : ∑ o : Quotient (MulAction.orbitRel G_x X), (genStabCard ι K Z T (eOrb o).1.out : ℂ)⁻¹ =
        (Nat.card X : ℂ) * (genStabCard ι K Z P x : ℂ)⁻¹ := by
      have hcard_Gx : Fintype.card G_x = genStabCard ι K Z P x := Nat.card_eq_fintype_card.symm
      have hGx_ne : (Fintype.card G_x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have horb_eq (o : Quotient (MulAction.orbitRel G_x X)) :
          (Fintype.card {x₀ : X // Quotient.mk (MulAction.orbitRel G_x X) x₀ = o} : ℂ) *
            (Fintype.card (MulAction.stabilizer G_x o.out) : ℂ) = (Fintype.card G_x : ℂ) := by
        let H_o := MulAction.stabilizer G_x o.out
        let e_o : G_x ⧸ H_o ≃ {x₀ : X // Quotient.mk (MulAction.orbitRel G_x X) x₀ = o} :=
          Equiv.ofBijective (fun c ↦ ⟨c.out • o.out,
              (Quotient.sound (s := MulAction.orbitRel G_x X) ⟨c.out, rfl⟩).trans (Quotient.out_eq o)⟩)
            ⟨fun c₁ c₂ h ↦ by
              rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, eq_comm]
              exact QuotientGroup.eq.mpr (by
                rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact congrArg Subtype.val h),
             fun ⟨x₀, hx₀⟩ ↦ by
              obtain ⟨g, hg⟩ := Quotient.exact (hx₀.trans (Quotient.out_eq o).symm)
              let c := QuotientGroup.mk (s := H_o) g
              have hs' : g⁻¹ * c.out ∈ H_o := QuotientGroup.eq.mp (QuotientGroup.out_eq' c).symm
              exact ⟨c, Subtype.ext (by
                dsimp only at hg ⊢
                rw [show c.out = g * (g⁻¹ * c.out) by group, mul_smul,
                  MulAction.mem_stabilizer_iff.mp hs', hg])⟩⟩
        let e_g : G_x ≃ (G_x ⧸ H_o) × H_o :=
          ⟨fun g ↦ let c := QuotientGroup.mk (s := H_o) g
              (c, ⟨c.out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' c)⟩),
            fun p ↦ p.1.out * p.2.1, fun _ ↦ by simp, fun ⟨c, s⟩ ↦ Prod.ext
              (by rw [← QuotientGroup.out_eq' c, QuotientGroup.eq]; simp)
              (Subtype.ext (by
                have hc : QuotientGroup.mk (s := H_o) (c.out * s.1) = c := by
                  rw [← QuotientGroup.out_eq' c]; exact QuotientGroup.eq.mpr (by simp)
                dsimp only; rw [hc]; group))⟩
        rw [← Fintype.card_congr e_o]
        exact_mod_cast (Fintype.card_prod (G_x ⧸ H_o) H_o).symm.trans (Fintype.card_congr e_g).symm
      calc ∑ o : Quotient (MulAction.orbitRel G_x X), (genStabCard ι K Z T (eOrb o).1.out : ℂ)⁻¹
          = ∑ o, (Fintype.card (MulAction.stabilizer G_x o.out) : ℂ)⁻¹ :=
            Finset.sum_congr rfl fun o _ ↦ by rw [hstab_eq o]
        _ = ∑ o, (Fintype.card {x₀ : X // Quotient.mk (MulAction.orbitRel G_x X) x₀ = o} : ℂ) *
              (Fintype.card G_x : ℂ)⁻¹ :=
            Finset.sum_congr rfl fun o _ ↦ by
              have hst_ne : (Fintype.card (MulAction.stabilizer G_x o.out) : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              field_simp [hst_ne, hGx_ne]; rw [mul_comm]; exact (horb_eq o).symm
        _ = (∑ o, (Fintype.card {x₀ : X // Quotient.mk (MulAction.orbitRel G_x X) x₀ = o} : ℂ)) *
              (Fintype.card G_x : ℂ)⁻¹ := (Finset.sum_mul _ _ _).symm
        _ = (Nat.card X : ℂ) * (genStabCard ι K Z P x : ℂ)⁻¹ := by
            rw [← hcard_Gx, ← Nat.card_eq_fintype_card]; congr 1; norm_cast
            simpa [Fintype.card_subtype] using (Finset.card_eq_sum_card_fiberwise
              (f := Quotient.mk (MulAction.orbitRel G_x X)) (s := Finset.univ) (t := Finset.univ)
              fun _ _ ↦ Finset.mem_univ _).symm
    let eSub : {r : Quotient (genDoubleCoset ι K T) // π r = q} ≃ (hsupp_T.toFinset.filter (fun r ↦ π r = q)) :=
      ⟨fun r ↦ ⟨r.1, Finset.mem_filter.mpr ⟨hsupp_T.mem_toFinset.mpr
          (show f r.1.out ≠ 0 by rw [hπ_val, r.2]; exact hsupp.mem_toFinset.mp hq), r.2⟩⟩,
        fun r ↦ ⟨r.1, (Finset.mem_filter.mp r.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hf_o (o : Quotient (MulAction.orbitRel G_x X)) : f ((eOrb.trans eSub) o).1.out = f x := by
      rw [hπ_val]; exact congrArg (fun z ↦ f z.out) (eOrb o).2
    rw [← Finset.sum_coe_sort (hsupp_T.toFinset.filter (fun r ↦ π r = q)),
      ← Equiv.sum_comp (eOrb.trans eSub) (fun r ↦ (genStabCard ι K Z T r.1.out : ℂ)⁻¹ * f r.1.out)]
    change (∑ o : Quotient (MulAction.orbitRel G_x X),
      (genStabCard ι K Z T (eOrb o).1.out : ℂ)⁻¹ * f ((eOrb.trans eSub) o).1.out) = _
    simp_rw [hf_o, ← Finset.sum_mul, horb_sum]; dsimp [x]; ring
  rw [tsum_eq_sum (s := hsupp.toFinset) (fun q hq ↦ by rw [show f q.out = 0 by simpa using hq, mul_zero]),
    tsum_eq_sum (s := hsupp_T.toFinset) (fun r hr ↦ by rw [show f r.out = 0 by simpa using hr, mul_zero]),
    Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := hsupp_T.toFinset) (t := hsupp.toFinset)
      (g := π) (fun r hr ↦ hsupp.mem_toFinset.mpr (show f (π r).out ≠ 0 by
        rw [← hπ_val]; exact hsupp_T.mem_toFinset.mp hr)) (fun r ↦ (genStabCard ι K Z T r.out : ℂ)⁻¹ * f r.out)]
  exact Finset.sum_congr rfl fun q hq ↦ (hfib_sum q hq).symm

def elemCentralizer {H : Type*} [Group H] (x : H) : Subgroup H where
  carrier := {t | t * x = x * t}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by show a * b * x = x * (a * b); rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by show a⁻¹ * x = x * a⁻¹; rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_assoc, mul_inv_cancel, mul_one]

lemma quat_not_center_of_ell {D : QuatAlg F} {δ : D.Carrierˣ} {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))
    (hnrd : D.nrd δ.val = (γ.det : F)) : δ ∉ D.centerUnits := by
  rintro ⟨c, hc⟩; obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hT : D.trd δ.val = 2 * (c : F) := by rw [← hc]; simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd]
  have hN : D.nrd δ.val = (c : F) ^ 2 := by rw [← hc]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
  have h0 := congrArg (realEmb τ) (show (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) ^ 2 - 4 * (γ.det : F) = 0 by
    rw [← htr, ← hnrd, hT, hN]; ring)
  simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero] at h0; linarith [hγ τ]

omit [IsTotallyReal F] in
lemma proj_quot_iso_range {H : Type*} [Group H] (Z P : Subgroup H) (x : H)
    (hZ : ∀ z ∈ Z, ∀ g : H, g * z = z * g) (hP : ∀ t : H, t ∈ P ↔ t * x * t⁻¹ * x⁻¹ ∈ Z) :
    ∃ χ : P →* Z, Nonempty ((P ⧸ (elemCentralizer x).subgroupOf P) ≃ χ.range) ∧
      ∀ z : Z, z ∈ χ.range ↔ ∃ t : H, t * x * t⁻¹ = z.1 * x := by
  let χ : P →* Z :=
    { toFun t := ⟨t.1 * x * t.1⁻¹ * x⁻¹, (hP t.1).mp t.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' t₁ t₂ := Subtype.ext (by
        change (t₁.1 * t₂.1) * x * (t₁.1 * t₂.1)⁻¹ * x⁻¹ = (t₁.1 * x * t₁.1⁻¹ * x⁻¹) * (t₂.1 * x * t₂.1⁻¹ * x⁻¹)
        have h2 := hZ _ ((hP t₂.1).mp t₂.2) t₁.1
        have h1 := hZ _ ((hP t₁.1).mp t₁.2) (t₂.1 * x * t₂.1⁻¹ * x⁻¹)
        rw [show (t₁.1 * t₂.1) * x * (t₁.1 * t₂.1)⁻¹ * x⁻¹ =
          t₁.1 * (t₂.1 * x * t₂.1⁻¹ * x⁻¹) * (x * t₁.1⁻¹ * x⁻¹) by group, h2,
          show (t₂.1 * x * t₂.1⁻¹ * x⁻¹) * t₁.1 * (x * t₁.1⁻¹ * x⁻¹) =
          (t₂.1 * x * t₂.1⁻¹ * x⁻¹) * (t₁.1 * x * t₁.1⁻¹ * x⁻¹) by group]; exact h1) }
  let e : (P ⧸ (elemCentralizer x).subgroupOf P) ≃ χ.range :=
    Equiv.ofBijective (Quotient.liftOn' · (fun t ↦ ⟨χ t, t, rfl⟩) fun t₁ t₂ h ↦ Subtype.ext (Subtype.ext (by
      have hcomm : (t₁.1⁻¹ * t₂.1) * x = x * (t₁.1⁻¹ * t₂.1) := QuotientGroup.leftRel_apply.mp h
      have hconj : t₂.1 * x * t₂.1⁻¹ = t₁.1 * x * t₁.1⁻¹ := by
        rw [show t₂.1 * x * t₂.1⁻¹ = t₁.1 * ((t₁.1⁻¹ * t₂.1) * x) * t₂.1⁻¹ by group, hcomm]; group
      change t₁.1 * x * t₁.1⁻¹ * x⁻¹ = t₂.1 * x * t₂.1⁻¹ * x⁻¹; rw [hconj])))
      ⟨fun a b h ↦ by
        induction a using Quotient.inductionOn' with | h t₁ =>
        induction b using Quotient.inductionOn' with | h t₂ =>
        apply QuotientGroup.eq.mpr
        have h1 : t₁.1 * x * t₁.1⁻¹ * x⁻¹ = t₂.1 * x * t₂.1⁻¹ * x⁻¹ := congrArg (Subtype.val ∘ Subtype.val) h
        change (t₁.1⁻¹ * t₂.1) * x = x * (t₁.1⁻¹ * t₂.1)
        rw [show (t₁.1⁻¹ * t₂.1) * x = t₁.1⁻¹ * ((t₂.1 * x * t₂.1⁻¹ * x⁻¹) * x * t₂.1) by group, ← h1]; group,
       fun ⟨z, t, ht⟩ ↦ ⟨QuotientGroup.mk t, Subtype.ext ht⟩⟩
  exact ⟨χ, ⟨e⟩, fun z ↦
    ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, by have := congrArg Subtype.val ht; dsimp [χ] at this; rw [← this]; group⟩,
     fun ⟨t, ht⟩ ↦ ⟨⟨t, (hP t).mpr (by rw [show t * x * t⁻¹ * x⁻¹ = z.1 by rw [ht]; group]; exact z.2)⟩,
       Subtype.ext (by dsimp [χ]; rw [ht]; group)⟩⟩⟩

omit [NumberField F] [IsTotallyReal F] in
lemma card_subgroup_le_two {G : Type*} [Group G] (R : Subgroup G) (s : G) (hs1 : s ≠ 1)
    (hR : ∀ x ∈ R, x = 1 ∨ x = s) : Finite R ∧ Nat.card R = if s ∈ R then 2 else 1 := by
  classical
  by_cases hs : s ∈ R
  · let e : R ≃ Fin 2 := ⟨fun x ↦ if x.1 = 1 then 0 else 1, fun i ↦ if i = 0 then 1 else ⟨s, hs⟩,
      fun x ↦ Subtype.ext (by rcases hR x.1 x.2 with h | h <;> simp [h, hs1]),
      fun i ↦ by fin_cases i <;> simp [hs1]⟩
    exact ⟨Finite.of_equiv _ e.symm, by simp [hs, Nat.card_congr e]⟩
  · let e : R ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ 1,
      fun x ↦ Subtype.ext ((hR x.1 x.2).resolve_right fun h ↦ hs (h ▸ x.2)).symm, fun _ ↦ rfl⟩
    exact ⟨Finite.of_equiv _ e.symm, by simp [hs, Nat.card_congr e]⟩


end Lib.HilbertGalois
