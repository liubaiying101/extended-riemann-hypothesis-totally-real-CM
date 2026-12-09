module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorAbelian
import Mathlib.Tactic.TypeStar

/-!
# Global-to-adelic torus double-coset unfolding

* `global_torus_unfold_sum`: unfolds a global double-coset orbital sum `L \ A / K` to an adelic
  double-coset orbital sum `T_𝔸 \ A / K` with exact global torus volume factor `τ`.
-/

@[expose] public section
noncomputable section

open Complex
open scoped Classical

namespace Lib.HilbertGalois

/-- Unfolds a global double-coset orbital sum `L \ A / K` to an adelic double-coset orbital sum
`T_𝔸 \ A / K` when `T_𝔸 ≤ A` is abelian, `L ≤ T_𝔸`, `Z ≤ L ⊓ K`, and every `U_q = T_𝔸 ⊓ K^q`
lies inside a common compact subgroup `M ≤ T_𝔸`. -/
theorem global_torus_unfold_sum {A : Type*} [Group A]
    (T_A L M Z : Subgroup A) (K : Subgroup A)
    (hT_comm : ∀ a ∈ T_A, ∀ b ∈ T_A, a * b = b * a)
    (hLT : L ≤ T_A) (hMT : M ≤ T_A) (hZ : Z ≤ L ⊓ K)
    (hZ_comm : ∀ z ∈ Z, ∀ a : A, z * a = a * z)
    (hUM : ∀ q : A, T_A ⊓ K.map (MulAut.conj q).toMonoidHom ≤ M)
    (hfin_fib : ∀ q : A,
      Finite (T_A ⧸ (L.subgroupOf T_A ⊔ (T_A ⊓ K.map (MulAut.conj q).toMonoidHom).subgroupOf T_A)))
    (hfin_M : ∀ q : A,
      Finite (M ⧸ (T_A ⊓ K.map (MulAut.conj q).toMonoidHom).subgroupOf M))
    (hfin_LU : ∀ q : A,
      Finite (↥(L.subgroupOf T_A ⊓ (T_A ⊓ K.map (MulAut.conj q).toMonoidHom).subgroupOf T_A) ⧸
        (Z.subgroupOf T_A).subgroupOf _))
    (hfin_TM : Finite (T_A ⧸ (L.subgroupOf T_A ⊔ M.subgroupOf T_A)))
    (hfin_LM : Finite (↥(L.subgroupOf T_A ⊓ M.subgroupOf T_A) ⧸ (Z.subgroupOf T_A).subgroupOf _))
    (f : A → ℂ)
    (hf_T : ∀ t ∈ T_A, ∀ x : A, f (t * x) = f x)
    (hf_K : ∀ k ∈ K, ∀ x : A, f (x * k) = f x)
    (hsupp : Set.Finite {q : DoubleCoset.Quotient (T_A : Set A) (K : Set A) | f q.out ≠ 0}) :
    let _ : CommGroup T_A := { mul_comm := fun a b ↦ Subtype.ext (hT_comm a.1 a.2 b.1 b.2) }
    ∑' p : Quotient (genDoubleCoset (L.subtype : L →* A) K ⊤),
        (genStabCard (L.subtype : L →* A) K (Z.subgroupOf L) ⊤ p.out : ℂ)⁻¹ * f p.out =
      ((Nat.card (T_A ⧸ (L.subgroupOf T_A ⊔ M.subgroupOf T_A)) : ℂ) /
        (Nat.card (↥(L.subgroupOf T_A ⊓ M.subgroupOf T_A) ⧸ (Z.subgroupOf T_A).subgroupOf _) : ℂ)) *
      ∑' q : DoubleCoset.Quotient (T_A : Set A) (K : Set A),
        (Nat.card (M ⧸ (T_A ⊓ K.map (MulAut.conj q.out).toMonoidHom).subgroupOf M) : ℂ) * f q.out := by
  let _ : CommGroup T_A := { mul_comm := fun a b ↦ Subtype.ext (hT_comm a.1 a.2 b.1 b.2) }
  let ι : L →* A := L.subtype
  let π : Quotient (genDoubleCoset ι K ⊤) → DoubleCoset.Quotient (T_A : Set A) (K : Set A) :=
    Quotient.lift (fun x ↦ DoubleCoset.mk T_A K x) fun _ _ ⟨t, u, h⟩ ↦
      DoubleCoset.eq.mpr ⟨t.1.1, hLT t.1.2, u.1, u.2, by rw [h]; rfl⟩
  have hπ_mk (p : Quotient (genDoubleCoset ι K ⊤)) :
      π p = DoubleCoset.mk T_A K p.out := congrArg π (Quotient.out_eq p).symm
  have hf_rel_T {x₁ x₂ : A} (h : DoubleCoset.mk T_A K x₁ = DoubleCoset.mk T_A K x₂) : f x₁ = f x₂ := by
    obtain ⟨t, ht, k, hk, h12⟩ := DoubleCoset.eq.mp h
    rw [h12, hf_K k hk, hf_T t ht]
  let Uq (x : A) : Subgroup A := T_A ⊓ K.map (MulAut.conj x).toMonoidHom
  let eFib (q : DoubleCoset.Quotient (T_A : Set A) (K : Set A)) :
      {p : Quotient (genDoubleCoset ι K ⊤) // π p = q} ≃
        (T_A ⧸ (L.subgroupOf T_A ⊔ (Uq q.out).subgroupOf T_A)) :=
    { toFun := fun ⟨p, hp⟩ ↦
        have hrel : DoubleCoset.mk T_A K q.out = DoubleCoset.mk T_A K p.out :=
          (DoubleCoset.out_eq' q).trans (hp.symm.trans (hπ_mk p))
        let h := DoubleCoset.eq.mp hrel
        QuotientGroup.mk ⟨h.choose, h.choose_spec.1⟩
      invFun := Quotient.lift (fun t : T_A ↦
          ⟨Quotient.mk (genDoubleCoset ι K ⊤) (t.1 * q.out),
            (DoubleCoset.eq.mpr ⟨t.1⁻¹, T_A.inv_mem t.2, 1, K.one_mem, by group⟩).trans
              (DoubleCoset.out_eq' q)⟩)
        fun t₁ t₂ ht ↦ Subtype.ext (Quotient.sound (s := genDoubleCoset ι K ⊤) (by
          obtain ⟨l, hl, u, hu, hlu⟩ := Subgroup.mem_sup.mp (QuotientGroup.leftRel_apply.mp ht)
          obtain ⟨k, hk, hku⟩ := hu.2
          have h1 : t₁.1⁻¹ * t₂.1 = l.1 * (q.out * k * q.out⁻¹) := by
            have := congrArg Subtype.val hlu; change l.1 * u.1 = t₁.1⁻¹ * t₂.1 at this
            rw [← this, show u.1 = q.out * k * q.out⁻¹ from hku.symm]
          refine ⟨⟨⟨l.1, hl⟩, trivial⟩, ⟨k, hk⟩, ?_⟩
          change t₂.1 * q.out = l.1 * (t₁.1 * q.out) * k
          have hcomm : l.1 * t₁.1 = t₁.1 * l.1 := hT_comm l.1 (hLT hl) t₁.1 t₁.2
          calc t₂.1 * q.out = t₁.1 * (t₁.1⁻¹ * t₂.1) * q.out := by group
            _ = t₁.1 * (l.1 * (q.out * k * q.out⁻¹)) * q.out := by rw [h1]
            _ = (t₁.1 * l.1) * q.out * k := by group
            _ = l.1 * (t₁.1 * q.out) * k := by rw [← hcomm]; group))
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (by
        dsimp only
        have hrel : DoubleCoset.mk T_A K q.out = DoubleCoset.mk T_A K p.out :=
          (DoubleCoset.out_eq' q).trans (hp.symm.trans (hπ_mk p))
        let h := DoubleCoset.eq.mp hrel
        obtain ⟨ht, k, hk, hpk⟩ := h.choose_spec
        change Quotient.mk (genDoubleCoset ι K ⊤) (h.choose * q.out) = p
        conv_rhs => rw [← Quotient.out_eq p]
        exact Quotient.sound (s := genDoubleCoset ι K ⊤) ⟨1, ⟨k, hk⟩, by simpa using hpk⟩)
      right_inv := fun c ↦ by
        induction c using Quotient.inductionOn' with | h t =>
        dsimp only
        let p : Quotient (genDoubleCoset ι K ⊤) := Quotient.mk _ (t.1 * q.out)
        have hp : π p = q :=
          (DoubleCoset.eq.mpr ⟨t.1⁻¹, T_A.inv_mem t.2, 1, K.one_mem, by group⟩).trans
            (DoubleCoset.out_eq' q)
        have hrel : DoubleCoset.mk T_A K q.out = DoubleCoset.mk T_A K p.out :=
          (DoubleCoset.out_eq' q).trans (hp.symm.trans (hπ_mk p))
        let h := DoubleCoset.eq.mp hrel
        obtain ⟨ht', k', hk', hpk'⟩ := h.choose_spec
        obtain ⟨l, k₁, hp_out⟩ := Quotient.exact (Quotient.out_eq p)
        apply QuotientGroup.eq.mpr
        change (⟨h.choose, ht'⟩ : T_A)⁻¹ * t ∈ L.subgroupOf T_A ⊔ (Uq q.out).subgroupOf T_A
        have h1 : t.1 * q.out = l.1.1 * (h.choose * q.out * k') * k₁.1 := by
          have hp' : t.1 * q.out = l.1.1 * p.out * k₁.1 := hp_out
          rw [hpk'] at hp'; exact hp'
        have h2 : h.choose⁻¹ * t.1 = l.1.1 * (q.out * (k' * k₁.1) * q.out⁻¹) := by
          have hcomm := hT_comm l.1.1 (hLT l.1.2) h.choose ht'
          calc h.choose⁻¹ * t.1 = h.choose⁻¹ * (t.1 * q.out) * q.out⁻¹ := by group
            _ = h.choose⁻¹ * (l.1.1 * (h.choose * q.out * k') * k₁.1) * q.out⁻¹ := by rw [h1]
            _ = (h.choose⁻¹ * (h.choose * l.1.1)) * (q.out * (k' * k₁.1) * q.out⁻¹) := by
                  rw [← hcomm]; group
            _ = l.1.1 * (q.out * (k' * k₁.1) * q.out⁻¹) := by group
        have hmem_TA : q.out * (k' * k₁.1) * q.out⁻¹ ∈ T_A := by
          have h3 : q.out * (k' * k₁.1) * q.out⁻¹ = l.1.1⁻¹ * (h.choose⁻¹ * t.1) := by rw [h2]; group
          rw [h3]; exact T_A.mul_mem (T_A.inv_mem (hLT l.1.2)) (T_A.mul_mem (T_A.inv_mem ht') t.2)
        have hq_u : (⟨h.choose, ht'⟩ : T_A)⁻¹ * t =
            ⟨l.1.1, hLT l.1.2⟩ * ⟨q.out * (k' * k₁.1) * q.out⁻¹, hmem_TA⟩ :=
          Subtype.ext h2
        rw [hq_u]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left l.1.2)
          (Subgroup.mem_sup_right ⟨hmem_TA, k' * k₁.1, K.mul_mem hk' k₁.2, rfl⟩) }
  have hstab_eq (q : DoubleCoset.Quotient (T_A : Set A) (K : Set A))
      (p : Quotient (genDoubleCoset ι K ⊤)) (hp : π p = q) :
      genStabCard ι K (Z.subgroupOf L) ⊤ p.out =
        Nat.card (↥(L.subgroupOf T_A ⊓ (Uq q.out).subgroupOf T_A) ⧸ (Z.subgroupOf T_A).subgroupOf _) := by
    have hrel : DoubleCoset.mk T_A K q.out = DoubleCoset.mk T_A K p.out :=
      (DoubleCoset.out_eq' q).trans (hp.symm.trans (hπ_mk p))
    obtain ⟨t, ht, k, hk, hpk⟩ := DoubleCoset.eq.mp hrel
    let S₁ := (⊤ : Subgroup L) ⊓ (K.map (MulAut.conj p.out).toMonoidHom).comap ι
    let S₂ := L.subgroupOf T_A ⊓ (Uq q.out).subgroupOf T_A
    have hmem {l : L} : l ∈ S₁ ↔ (⟨l.1, hLT l.2⟩ : T_A) ∈ S₂ := by
      simp only [S₁, S₂, Subgroup.mem_inf, Subgroup.mem_top, true_and, Subgroup.mem_comap,
        Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.mem_subgroupOf,
        Uq, l.2, ι, Subgroup.coe_subtype]
      refine ⟨fun ⟨u, hu, hul⟩ ↦ ⟨hLT l.2, k * u * k⁻¹, K.mul_mem (K.mul_mem hk hu) (K.inv_mem hk), ?_⟩,
        fun ⟨_, u, hu, hul⟩ ↦ ⟨k⁻¹ * u * k, K.mul_mem (K.mul_mem (K.inv_mem hk) hu) hk, ?_⟩⟩
      · have hcomm := hT_comm l.1 (hLT l.2) t ht
        change q.out * (k * u * k⁻¹) * q.out⁻¹ = l.1
        calc q.out * (k * u * k⁻¹) * q.out⁻¹ = t⁻¹ * ((t * q.out * k) * u * (t * q.out * k)⁻¹) * t := by group
          _ = t⁻¹ * (p.out * u * p.out⁻¹) * t := by rw [← hpk]
          _ = t⁻¹ * l.1 * t := by rw [hul]
          _ = t⁻¹ * (t * l.1) := by rw [mul_assoc, hcomm]
          _ = l.1 := by group
      · have hcomm := hT_comm l.1 (hLT l.2) t ht
        change p.out * (k⁻¹ * u * k) * p.out⁻¹ = l.1
        calc p.out * (k⁻¹ * u * k) * p.out⁻¹ = (t * q.out * k) * (k⁻¹ * u * k) * (t * q.out * k)⁻¹ := by rw [hpk]
          _ = t * (q.out * u * q.out⁻¹) * t⁻¹ := by group
          _ = t * l.1 * t⁻¹ := by rw [hul]
          _ = (l.1 * t) * t⁻¹ := by rw [hcomm]
          _ = l.1 := by group
    let eS : (S₁ ⧸ (Z.subgroupOf L).subgroupOf S₁) ≃ (S₂ ⧸ (Z.subgroupOf T_A).subgroupOf S₂) :=
      { toFun := Quotient.map' (fun s ↦ ⟨⟨s.1.1, hLT s.1.2⟩, hmem.mp s.2⟩) fun _ _ h ↦ by
          have h' := QuotientGroup.leftRel_apply.mp h; exact QuotientGroup.leftRel_apply.mpr h'
        invFun := Quotient.map' (fun s ↦ ⟨⟨s.1.1, s.2.1⟩, hmem.mpr s.2⟩) fun _ _ h ↦ by
          have h' := QuotientGroup.leftRel_apply.mp h; exact QuotientGroup.leftRel_apply.mpr h'
        left_inv a := by induction a using Quotient.inductionOn' with | h _ => rfl
        right_inv a := by induction a using Quotient.inductionOn' with | h _ => rfl }
    exact Nat.card_congr eS
  have hsupp_p : Set.Finite {p : Quotient (genDoubleCoset ι K ⊤) | f p.out ≠ 0} := by
    refine (hsupp.biUnion (t := fun q ↦ {p | π p = q}) fun q _ ↦ ?_).subset fun p hp ↦ ?_
    · have _ := hfin_fib q.out
      have _ : Finite {p : Quotient (genDoubleCoset ι K ⊤) // π p = q} := Finite.of_equiv _ (eFib q).symm
      exact Set.toFinite _
    · refine Set.mem_iUnion₂.mpr ⟨π p, ?_, rfl⟩
      have heq := hf_rel_T ((hπ_mk p).symm.trans (DoubleCoset.out_eq' (π p)).symm)
      show f (Quotient.out (π p)) ≠ 0; rwa [← heq]
  let sQ := hsupp.toFinset; let sP := hsupp_p.toFinset
  rw [tsum_eq_sum (s := sP) fun p hp ↦ by
      have h0 : f p.out = 0 := by by_contra hne; exact hp (hsupp_p.mem_toFinset.mpr hne)
      simp [h0],
    tsum_eq_sum (s := sQ) fun q hq ↦ by
      have h0 : f q.out = 0 := by by_contra hne; exact hq (hsupp.mem_toFinset.mpr hne)
      simp [h0],
    Finset.mul_sum]
  have hmaps : ∀ p ∈ sP, π p ∈ sQ := fun p hp ↦ hsupp.mem_toFinset.mpr (by
    have hne : f p.out ≠ 0 := hsupp_p.mem_toFinset.mp hp
    have heq := hf_rel_T ((hπ_mk p).symm.trans (DoubleCoset.out_eq' (π p)).symm)
    show f (Quotient.out (π p)) ≠ 0; rwa [← heq])
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have _ := hfin_fib q.out; have _ := hfin_M q.out; have _ := hfin_LU q.out
  have _ : Finite {p : Quotient (genDoubleCoset ι K ⊤) // π p = q} := Finite.of_equiv _ (eFib q).symm
  let _ : Fintype {p : Quotient (genDoubleCoset ι K ⊤) // π p = q} := Fintype.ofFinite _
  have hfib_sum : (∑ p ∈ sP.filter (fun p ↦ π p = q),
      (genStabCard ι K (Z.subgroupOf L) ⊤ p.out : ℂ)⁻¹ * f p.out) =
      (Nat.card (T_A ⧸ (L.subgroupOf T_A ⊔ (Uq q.out).subgroupOf T_A)) : ℂ) *
      ((Nat.card (↥(L.subgroupOf T_A ⊓ (Uq q.out).subgroupOf T_A) ⧸
          (Z.subgroupOf T_A).subgroupOf _) : ℂ)⁻¹ * f q.out) := by
    have hsub : (∑ p ∈ sP.filter (fun p ↦ π p = q),
        (genStabCard ι K (Z.subgroupOf L) ⊤ p.out : ℂ)⁻¹ * f p.out) =
        ∑ p : {p : Quotient (genDoubleCoset ι K ⊤) // π p = q},
          (genStabCard ι K (Z.subgroupOf L) ⊤ p.1.out : ℂ)⁻¹ * f p.1.out := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun p : {p // π p = q} ↦ p.1 ∈ sP)
        (Finset.filter_subset _ _) fun p _ hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have h0 : f p.1.out = 0 := by by_contra hne; exact hp (hsupp_p.mem_toFinset.mpr hne)
          simp [h0]]
      exact (Finset.sum_nbij (fun p : {p // π p = q} ↦ p.1)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, p.2⟩)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hsub, Finset.sum_congr rfl fun p _ ↦ by
        rw [hstab_eq q p.1 p.2, hf_rel_T ((hπ_mk p.1).symm.trans (p.2.trans (DoubleCoset.out_eq' q).symm))],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_congr (eFib q)]
  rw [hfib_sum]
  have hZ_sub : Z.subgroupOf T_A ≤ L.subgroupOf T_A ⊓ (Uq q.out).subgroupOf T_A := fun z hz ↦
    ⟨(hZ hz).1, z.2, z.1, (hZ hz).2, by
      change q.out * z.1 * q.out⁻¹ = z.1
      rw [← hZ_comm z.1 hz q.out, mul_inv_cancel_right]⟩
  have hUM_sub : (Uq q.out).subgroupOf T_A ≤ M.subgroupOf T_A := fun _ hx ↦ hUM q.out hx
  let eM : (↥(M.subgroupOf T_A) ⧸ ((Uq q.out).subgroupOf T_A).subgroupOf (M.subgroupOf T_A)) ≃
      (M ⧸ (Uq q.out).subgroupOf M) :=
    { toFun := Quotient.map' (fun m ↦ ⟨m.1.1, m.2⟩) fun _ _ h ↦ by
        have h' := QuotientGroup.leftRel_apply.mp h; exact QuotientGroup.leftRel_apply.mpr h'
      invFun := Quotient.map' (fun m ↦ ⟨⟨m.1, hMT m.2⟩, m.2⟩) fun _ _ h ↦ by
        have h' := QuotientGroup.leftRel_apply.mp h; exact QuotientGroup.leftRel_apply.mpr h'
      left_inv a := by induction a using Quotient.inductionOn' with | h _ => rfl
      right_inv a := by induction a using Quotient.inductionOn' with | h _ => rfl }
  have hM_card : Nat.card (↥(M.subgroupOf T_A) ⧸ ((Uq q.out).subgroupOf T_A).subgroupOf (M.subgroupOf T_A)) =
      Nat.card (M ⧸ (Uq q.out).subgroupOf M) := Nat.card_congr eM
  have _ : Finite (↥(M.subgroupOf T_A) ⧸ ((Uq q.out).subgroupOf T_A).subgroupOf (M.subgroupOf T_A)) :=
    Finite.of_equiv _ eM.symm
  have hw := abelian_torus_factor_weight (L.subgroupOf T_A) ((Uq q.out).subgroupOf T_A)
    (M.subgroupOf T_A) (Z.subgroupOf T_A) hUM_sub hZ_sub
  rw [hM_card] at hw
  calc (Nat.card (T_A ⧸ (L.subgroupOf T_A ⊔ (Uq q.out).subgroupOf T_A)) : ℂ) *
      ((Nat.card (↥(L.subgroupOf T_A ⊓ (Uq q.out).subgroupOf T_A) ⧸
        (Z.subgroupOf T_A).subgroupOf _) : ℂ)⁻¹ * f q.out)
      = ((Nat.card (T_A ⧸ (L.subgroupOf T_A ⊔ (Uq q.out).subgroupOf T_A)) : ℂ) /
          (Nat.card (↥(L.subgroupOf T_A ⊓ (Uq q.out).subgroupOf T_A) ⧸
            (Z.subgroupOf T_A).subgroupOf _) : ℂ)) * f q.out := by ring
    _ = _ := by rw [hw]; ring

end Lib.HilbertGalois
