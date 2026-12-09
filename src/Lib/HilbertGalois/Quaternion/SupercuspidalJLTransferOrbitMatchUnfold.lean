module

public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Double-coset level unfolding (`T \ G / K₀` over `T \ G / K'`)

Provides `sjlDoubleCoset`, `sjlStab`, `mem_sjlStab_iff`, and `unfold_level_index`.
-/

@[expose] public section
noncomputable section

open scoped Classical Pointwise

namespace Lib.HilbertGalois.SJL

/-- Generic double-coset setoid `T \ G / K` along `ι : H →* G`. -/
def sjlDoubleCoset {H G : Type*} [Group H] [Group G] (ι : H →* G)
    (K : Subgroup G) (T : Subgroup H) : Setoid G where
  r g₁ g₂ := ∃ (t : T) (u : K), g₂ = ι t.1 * g₁ * u.1
  iseqv :=
    ⟨fun g ↦ ⟨1, 1, by simp⟩,
     fun ⟨t, u, h⟩ ↦ ⟨t⁻¹, u⁻¹, by rw [h, Subgroup.coe_inv, map_inv, Subgroup.coe_inv]; group⟩,
     fun ⟨t₁, u₁, h₁⟩ ⟨t₂, u₂, h₂⟩ ↦ ⟨t₂ * t₁, u₁ * u₂, by
       rw [h₂, h₁, Subgroup.coe_mul, map_mul, Subgroup.coe_mul]; group⟩⟩

/-- Stabilizer `T ∩ g K g⁻¹` inside `H` along `ι : H →* G`. -/
def sjlStab {H G : Type*} [Group H] [Group G] (ι : H →* G)
    (K : Subgroup G) (T : Subgroup H) (g : G) : Subgroup H :=
  T ⊓ (K.map (MulAut.conj g).toMonoidHom).comap ι

lemma mem_sjlStab_iff {H G : Type*} [Group H] [Group G] (ι : H →* G)
    (K : Subgroup G) (T : Subgroup H) (g : G) (t : H) :
    t ∈ sjlStab ι K T g ↔ t ∈ T ∧ g⁻¹ * ι t * g ∈ K := by
  simp only [sjlStab, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine and_congr Iff.rfl ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun h ↦ ⟨_, h, by group⟩⟩
  rwa [show g⁻¹ * ι t * g = u by rw [← h]; group]

/-- Unfolding `T \ G / K₀` over `T \ G / K'` when every `K₀`-stabilizer in `T` equals `Z`. -/
theorem unfold_level_index {H G : Type*} [Group H] [Group G] (ι : H →* G)
    (K₀ K' : Subgroup G) (hK : K₀ ≤ K') (T Z : Subgroup H) (_hZT : Z ≤ T)
    (hZ_norm : ∀ t ∈ T, ∀ z ∈ Z, t * z * t⁻¹ ∈ Z)
    (hZ_K₀ : ∀ g : G, sjlStab ι K₀ T g = Z)
    [Finite (K' ⧸ K₀.subgroupOf K')]
    (f : G → ℂ)
    (hf_T : ∀ t ∈ T, ∀ g, f (ι t * g) = f g)
    (hf_K' : ∀ u ∈ K', ∀ g, f (g * u) = f g)
    (hsupp : Set.Finite {q : Quotient (sjlDoubleCoset ι K₀ T) | f q.out ≠ 0}) :
    Set.Finite {p : Quotient (sjlDoubleCoset ι K' T) | f p.out ≠ 0} ∧
    (∀ g : G, Finite (sjlStab ι K' T g ⧸ Z.subgroupOf (sjlStab ι K' T g))) ∧
    ∑' q : Quotient (sjlDoubleCoset ι K₀ T), f q.out =
      (Nat.card (K' ⧸ K₀.subgroupOf K') : ℂ) *
        ∑' p : Quotient (sjlDoubleCoset ι K' T),
          ((Nat.card (sjlStab ι K' T p.out ⧸ Z.subgroupOf (sjlStab ι K' T p.out)) : ℂ)⁻¹) *
            f p.out := by
  let π : Quotient (sjlDoubleCoset ι K₀ T) → Quotient (sjlDoubleCoset ι K' T) :=
    Quotient.map' id fun _ _ ⟨t, u, h⟩ ↦ ⟨t, ⟨u.1, hK u.2⟩, h⟩
  have hπ_mk (q) : π q = Quotient.mk (sjlDoubleCoset ι K' T) q.out :=
    congrArg π (Quotient.out_eq q).symm
  have hf_rel {g₁ g₂ : G} (h : (sjlDoubleCoset ι K' T).r g₁ g₂) : f g₁ = f g₂ := by
    obtain ⟨t, u, rfl⟩ := h; rw [hf_K' u.1 u.2, hf_T t.1 t.2]
  have hf_π (q) : f q.out = f (π q).out :=
    hf_rel (Quotient.exact ((hπ_mk q).symm.trans (Quotient.out_eq (π q)).symm))
  have hfin_S (g : G) : Finite (sjlStab ι K' T g ⧸ Z.subgroupOf (sjlStab ι K' T g)) := by
    let S := sjlStab ι K' T g
    let φ : S → K' ⧸ K₀.subgroupOf K' := fun s ↦
      QuotientGroup.mk ⟨g⁻¹ * ι s.1 * g, ((mem_sjlStab_iff ι K' T g s.1).mp s.2).2⟩
    refine Finite.of_injective (Quotient.liftOn' · φ fun s₁ s₂ h ↦ QuotientGroup.eq.mpr ?_) fun a b h ↦ ?_
    · have hs : s₁⁻¹ * s₂ ∈ Z.subgroupOf S := QuotientGroup.leftRel_apply.mp h
      have hK₀ : g⁻¹ * ι (s₁.1⁻¹ * s₂.1) * g ∈ K₀ :=
        ((mem_sjlStab_iff ι K₀ T g _).mp ((hZ_K₀ g).symm ▸ hs)).2
      simpa [Subgroup.mem_subgroupOf, map_mul, map_inv, mul_assoc] using hK₀
    · induction a using Quotient.inductionOn' with | h s₁ =>
      induction b using Quotient.inductionOn' with | h s₂ =>
      have h' : (QuotientGroup.mk ⟨g⁻¹ * ι s₁.1 * g, ((mem_sjlStab_iff ι K' T g s₁.1).mp s₁.2).2⟩ :
          K' ⧸ K₀.subgroupOf K') =
        QuotientGroup.mk ⟨g⁻¹ * ι s₂.1 * g, ((mem_sjlStab_iff ι K' T g s₂.1).mp s₂.2).2⟩ := h
      have hK₀ : (⟨g⁻¹ * ι s₁.1 * g, _⟩ : K')⁻¹ * ⟨g⁻¹ * ι s₂.1 * g, _⟩ ∈ K₀.subgroupOf K' :=
        QuotientGroup.eq.mp h'
      have hs : s₁.1⁻¹ * s₂.1 ∈ sjlStab ι K₀ T g := (mem_sjlStab_iff ι K₀ T g _).mpr
        ⟨T.mul_mem (T.inv_mem s₁.2.1) s₂.2.1, by simpa [Subgroup.mem_subgroupOf, map_mul, map_inv, mul_assoc] using hK₀⟩
      rw [hZ_K₀ g] at hs
      exact QuotientGroup.eq.mpr hs
  have hsupp_p : Set.Finite {p : Quotient (sjlDoubleCoset ι K' T) | f p.out ≠ 0} :=
    (hsupp.image π).subset fun p hp ↦ ⟨Quotient.mk (sjlDoubleCoset ι K₀ T) p.out,
      by change f (Quotient.mk (sjlDoubleCoset ι K₀ T) p.out).out ≠ 0
         rwa [hf_π, show π (Quotient.mk (sjlDoubleCoset ι K₀ T) p.out) = p from Quotient.out_eq p],
      Quotient.out_eq p⟩
  have hfib_card (p : Quotient (sjlDoubleCoset ι K' T)) :
      Finite {q : Quotient (sjlDoubleCoset ι K₀ T) // π q = p} ∧
      Nat.card {q : Quotient (sjlDoubleCoset ι K₀ T) // π q = p} *
        Nat.card (sjlStab ι K' T p.out ⧸ Z.subgroupOf (sjlStab ι K' T p.out)) =
        Nat.card (K' ⧸ K₀.subgroupOf K') := by
    let g := p.out
    let S := sjlStab ι K' T g
    have : (Z.subgroupOf S).Normal := ⟨fun {n} hn s ↦ hZ_norm s.1 s.2.1 n.1 hn⟩
    let Q := S ⧸ Z.subgroupOf S
    let X := K' ⧸ K₀.subgroupOf K'
    have _ : Finite Q := hfin_S g
    let _ := Fintype.ofFinite Q; let _ := Fintype.ofFinite X
    let _ : MulAction Q X :=
      { smul q₀ x := Quotient.liftOn' q₀
          (fun s ↦ Quotient.liftOn' x
            (fun k ↦ QuotientGroup.mk (⟨g⁻¹ * ι s.1 * g, ((mem_sjlStab_iff ι K' T g s.1).mp s.2).2⟩ * k))
            fun k₁ k₂ hk ↦ QuotientGroup.eq.mpr (by
              have hk' : k₁⁻¹ * k₂ ∈ K₀.subgroupOf K' := QuotientGroup.leftRel_apply.mp hk
              change (⟨g⁻¹ * ι s.1 * g, _⟩ * k₁)⁻¹ * (⟨g⁻¹ * ι s.1 * g, _⟩ * k₂) ∈ K₀.subgroupOf K'
              simpa [Subgroup.mem_subgroupOf, mul_assoc] using hk'))
          fun s₁ s₂ hs ↦ by
            induction x using Quotient.inductionOn' with | h k =>
            have hs' : s₁⁻¹ * s₂ ∈ Z.subgroupOf S := QuotientGroup.leftRel_apply.mp hs
            have hk' : (g * k.1)⁻¹ * ι (s₁.1⁻¹ * s₂.1) * (g * k.1) ∈ K₀ :=
              ((mem_sjlStab_iff ι K₀ T (g * k.1) _).mp ((hZ_K₀ (g * k.1)).symm ▸ hs')).2
            apply QuotientGroup.eq.mpr
            change (⟨g⁻¹ * ι s₁.1 * g, _⟩ * k)⁻¹ * (⟨g⁻¹ * ι s₂.1 * g, _⟩ * k) ∈ K₀.subgroupOf K'
            simpa [Subgroup.mem_subgroupOf, map_mul, map_inv, mul_assoc] using hk'
        one_smul x := by induction x using Quotient.inductionOn' with | h k =>
          change QuotientGroup.mk (⟨g⁻¹ * ι 1 * g, _⟩ * k) = QuotientGroup.mk k
          congr 1; ext; simp
        mul_smul q₁ q₂ x := by
          induction q₁ using Quotient.inductionOn' with | h s₁ =>
          induction q₂ using Quotient.inductionOn' with | h s₂ =>
          induction x using Quotient.inductionOn' with | h k =>
          change QuotientGroup.mk (⟨g⁻¹ * ι (s₁.1 * s₂.1) * g, _⟩ * k) =
            QuotientGroup.mk (⟨g⁻¹ * ι s₁.1 * g, _⟩ * (⟨g⁻¹ * ι s₂.1 * g, _⟩ * k))
          congr 1; ext; simp [map_mul, mul_assoc] }
    have hfree : ∀ (x : X) (q₀ : Q), q₀ • x = x → q₀ = 1 := fun x q₀ hq ↦ by
      induction x using Quotient.inductionOn' with | h k =>
      induction q₀ using Quotient.inductionOn' with | h s =>
      have hk0 : (⟨g⁻¹ * ι s.1 * g, ((mem_sjlStab_iff ι K' T g s.1).mp s.2).2⟩ * k)⁻¹ * k ∈
          K₀.subgroupOf K' := QuotientGroup.eq.mp hq
      have hmem : s.1⁻¹ ∈ sjlStab ι K₀ T (g * k.1) := (mem_sjlStab_iff ι K₀ T (g * k.1) _).mpr
        ⟨T.inv_mem s.2.1, by simpa [Subgroup.mem_subgroupOf, map_inv, mul_assoc] using hk0⟩
      rw [hZ_K₀ (g * k.1)] at hmem
      have hsZ : s.1 ∈ Z := by simpa using Z.inv_mem hmem
      exact (QuotientGroup.eq_one_iff _).mpr hsZ
    let eOrb : Quotient (MulAction.orbitRel Q X) ≃ {q : Quotient (sjlDoubleCoset ι K₀ T) // π q = p} :=
      Equiv.ofBijective
        (fun o ↦ Quotient.liftOn' o
          (fun x ↦ ⟨Quotient.liftOn' x (fun k ↦ Quotient.mk (sjlDoubleCoset ι K₀ T) (g * k.1))
            fun k₁ k₂ hk ↦ Quotient.sound (s := sjlDoubleCoset ι K₀ T) (by
              have hk' : k₁⁻¹ * k₂ ∈ K₀.subgroupOf K' := QuotientGroup.leftRel_apply.mp hk
              exact ⟨1, ⟨k₁.1⁻¹ * k₂.1, hk'⟩, by simp [mul_assoc]⟩),
            by induction x using Quotient.inductionOn' with | h k =>
              exact (Quotient.sound (s := sjlDoubleCoset ι K' T) ⟨1, k, by simp [g]⟩).symm.trans
                (Quotient.out_eq p)⟩)
          fun x₁ x₂ ⟨q₀, hq⟩ ↦ Subtype.ext <| by
            subst hq; induction q₀ using Quotient.inductionOn' with | h s =>
            induction x₂ using Quotient.inductionOn' with | h k =>
            exact (Quotient.sound (s := sjlDoubleCoset ι K₀ T)
              ⟨⟨s.1, s.2.1⟩, 1, by change g * ((g⁻¹ * ι s.1 * g) * k.1) = ι s.1 * (g * k.1) * 1; group⟩).symm)
        ⟨fun o₁ o₂ h ↦ by
          induction o₁ using Quotient.inductionOn' with | h x₁ =>
          induction o₂ using Quotient.inductionOn' with | h x₂ =>
          induction x₁ using Quotient.inductionOn' with | h k₁ =>
          induction x₂ using Quotient.inductionOn' with | h k₂ =>
          obtain ⟨t, u, hu⟩ := Quotient.exact (congrArg Subtype.val h)
          have htg : g⁻¹ * ι t.1 * g = k₂.1 * u.1⁻¹ * k₁.1⁻¹ := by
            calc g⁻¹ * ι t.1 * g = g⁻¹ * (ι t.1 * (g * k₁.1) * u.1) * u.1⁻¹ * k₁.1⁻¹ := by group
              _ = g⁻¹ * (g * k₂.1) * u.1⁻¹ * k₁.1⁻¹ := by rw [← hu]
              _ = k₂.1 * u.1⁻¹ * k₁.1⁻¹ := by group
          have ht : t.1⁻¹ ∈ S := (mem_sjlStab_iff ι K' T g t.1⁻¹).mpr
            ⟨T.inv_mem t.2, by
              rw [show g⁻¹ * ι t.1⁻¹ * g = (g⁻¹ * ι t.1 * g)⁻¹ by rw [map_inv]; group, htg]
              exact K'.inv_mem (K'.mul_mem (K'.mul_mem k₂.2 (K'.inv_mem (hK u.2))) (K'.inv_mem k₁.2))⟩
          exact Quotient.sound ⟨QuotientGroup.mk ⟨t.1⁻¹, ht⟩, QuotientGroup.eq.mpr <| by
            change ((⟨g⁻¹ * ι t.1⁻¹ * g, _⟩ : K') * k₂)⁻¹ * k₁ ∈ K₀.subgroupOf K'
            change (g⁻¹ * ι t.1⁻¹ * g * k₂.1)⁻¹ * k₁.1 ∈ K₀
            rw [show g⁻¹ * ι t.1⁻¹ * g = (g⁻¹ * ι t.1 * g)⁻¹ by rw [map_inv]; group, htg]
            simp [mul_assoc, u.2]⟩,
         fun ⟨q, hq⟩ ↦ by
          obtain ⟨t, k, hk⟩ := Quotient.exact ((Quotient.out_eq p).trans (hq.symm.trans (hπ_mk q)))
          refine ⟨Quotient.mk _ (QuotientGroup.mk k), Subtype.ext ?_⟩
          change Quotient.mk (sjlDoubleCoset ι K₀ T) (g * k.1) = q
          exact (Quotient.sound (s := sjlDoubleCoset ι K₀ T)
            ⟨t, 1, by dsimp [g]; rw [hk, mul_one, mul_assoc]⟩).trans (Quotient.out_eq q)⟩
    have _ : Finite {q : Quotient (sjlDoubleCoset ι K₀ T) // π q = p} := Finite.of_equiv _ eOrb
    refine ⟨inferInstance, ?_⟩
    rw [← Nat.card_congr eOrb, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have horb (o : Quotient (MulAction.orbitRel Q X)) :
        Fintype.card {x : X // Quotient.mk (MulAction.orbitRel Q X) x = o} = Fintype.card Q := by
      let e : Q ≃ {x : X // Quotient.mk (MulAction.orbitRel Q X) x = o} :=
        Equiv.ofBijective
          (fun q₀ ↦ ⟨q₀ • o.out, (Quotient.sound (s := MulAction.orbitRel Q X) ⟨q₀, rfl⟩).trans (Quotient.out_eq o)⟩)
          ⟨fun q₁ q₂ h ↦ by
            have h1 : (q₂⁻¹ * q₁) • o.out = o.out := by
              rw [mul_smul, show q₁ • o.out = q₂ • o.out from congrArg Subtype.val h, inv_smul_smul]
            exact eq_of_inv_mul_eq_one (hfree o.out _ h1) |>.symm,
           fun ⟨x, hx⟩ ↦ by
            obtain ⟨q₀, hq₀⟩ := Quotient.exact (hx.trans (Quotient.out_eq o).symm)
            exact ⟨q₀, Subtype.ext hq₀⟩⟩
      exact (Fintype.card_congr e).symm
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (MulAction.orbitRel Q X))
      (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    simp only [Finset.card_univ, ← Fintype.card_subtype, horb, Finset.sum_const, smul_eq_mul] at hsum
    exact hsum.symm
  refine ⟨hsupp_p, hfin_S, ?_⟩
  rw [tsum_eq_sum (s := hsupp.toFinset) fun q hq ↦ by by_contra h0; exact hq (hsupp.mem_toFinset.mpr h0),
    tsum_eq_sum (s := hsupp_p.toFinset) fun p hp ↦ by
      rw [show f p.out = 0 by by_contra h0; exact hp (hsupp_p.mem_toFinset.mpr h0), mul_zero],
    ← Finset.sum_fiberwise_of_maps_to (s := hsupp.toFinset) (t := hsupp_p.toFinset) (g := π)
      (fun q hq ↦ hsupp_p.mem_toFinset.mpr (by
        change f (π q).out ≠ 0; rw [← hf_π]; exact hsupp.mem_toFinset.mp hq)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨_, hcard⟩ := hfib_card p
  have _ : Finite (sjlStab ι K' T p.out ⧸ Z.subgroupOf (sjlStab ι K' T p.out)) := hfin_S p.out
  let _ := Fintype.ofFinite {q : Quotient (sjlDoubleCoset ι K₀ T) // π q = p}
  have hflt : (hsupp.toFinset.filter fun q ↦ π q = p).card =
      Nat.card {q : Quotient (sjlDoubleCoset ι K₀ T) // π q = p} := by
    let eF : ↥(hsupp.toFinset.filter fun q ↦ π q = p) ≃ {q : Quotient (sjlDoubleCoset ι K₀ T) // π q = p} :=
      ⟨fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2⟩,
       fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨hsupp.mem_toFinset.mpr (by
         change f q.1.out ≠ 0; rw [hf_π, q.2]; exact hsupp_p.mem_toFinset.mp hp), q.2⟩⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_coe, Fintype.card_congr eF, Nat.card_eq_fintype_card]
  have hsum_f : ∑ q ∈ hsupp.toFinset with π q = p, f q.out =
      ((hsupp.toFinset.filter fun q ↦ π q = p).card : ℂ) * f p.out := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [hf_π, (Finset.mem_filter.mp hq).2]
  rw [hsum_f, hflt]
  have hS_ne : (Nat.card (sjlStab ι K' T p.out ⧸ Z.subgroupOf (sjlStab ι K' T p.out)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcardC : (Nat.card {q : Quotient (sjlDoubleCoset ι K₀ T) // π q = p} : ℂ) *
      (Nat.card (sjlStab ι K' T p.out ⧸ Z.subgroupOf (sjlStab ι K' T p.out)) : ℂ) =
      (Nat.card (K' ⧸ K₀.subgroupOf K') : ℂ) := by exact_mod_cast hcard
  rw [← mul_assoc]; congr 1
  rw [eq_mul_inv_iff_mul_eq₀ hS_ne]
  exact hcardC

end Lib.HilbertGalois.SJL
