module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP11
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP05
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma virtual_char_eq_irred_of_norm_one {G : Type} [Group G] [Fintype G]
    (L₁ L₂ : List (IrredData G))
    {χ : G → ℂ}
    (hχ : ∀ g, χ g = (L₁.map fun d => d.rep.character g).sum -
      (L₂.map fun d => d.rep.character g).sum)
    (hnorm : (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g * χ g⁻¹ = 1)
    (hpos : 0 < (χ 1).re) :
    ∃ d : IrredData G, ∀ g : G, χ g = d.rep.character g := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let D := dedupIso (L₁ ++ L₂)
  have huniq : ∀ i j : Fin D.length, i ≠ j → IsEmpty (D[i].rep.Equiv D[j].rep) :=
    dedupIso_pairwise_not_equiv (L₁ ++ L₂)
  have hpick (x : IrredData G) (hx : x ∈ L₁ ++ L₂) :
      ∃ i : Fin D.length, Nonempty (x.rep.Equiv D[i].rep) := by
    obtain ⟨y, hyD, hy⟩ := dedupIso_mem_equiv (L₁ ++ L₂) hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyD
    exact ⟨⟨i, hi⟩, hy⟩
  have hsum_list : ∀ L : List (IrredData G), (∀ x ∈ L, x ∈ L₁ ++ L₂) → ∀ g : G,
      (L.map fun d => d.rep.character g).sum =
        ∑ i : Fin D.length, ((L.countP (fun x => decide (Nonempty (x.rep.Equiv D[i].rep))) : ℕ) : ℂ) *
          D[i].rep.character g := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro hsub g
      obtain ⟨i₀, ⟨e₀⟩⟩ := hpick x (hsub x List.mem_cons_self)
      have hxs := ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) g
      have hx_ch : x.rep.character g = D[i₀].rep.character g :=
        congrFun (Representation.char_iso e₀) g
      have hiff (i : Fin D.length) : Nonempty (x.rep.Equiv D[i].rep) ↔ i = i₀ := by
        constructor
        · rintro ⟨e⟩
          by_contra hne
          exact (huniq i₀ i (Ne.symm hne)).false (e₀.symm.trans e)
        · rintro rfl; exact ⟨e₀⟩
      rw [List.map_cons, List.sum_cons, hx_ch, hxs]
      have hstep : ∑ i : Fin D.length,
          (((List.countP (fun y => decide (Nonempty (y.rep.Equiv D[i].rep))) (x :: xs) : ℕ) : ℂ) *
            D[i].rep.character g) =
          D[i₀].rep.character g +
            ∑ i : Fin D.length,
              ((xs.countP (fun y => decide (Nonempty (y.rep.Equiv D[i].rep))) : ℕ) : ℂ) *
                D[i].rep.character g := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀ : ((List.countP (fun y => decide (Nonempty (y.rep.Equiv D[i₀].rep))) (x :: xs) : ℕ) : ℂ) *
            D[i₀].rep.character g =
            D[i₀].rep.character g +
              ((xs.countP (fun y => decide (Nonempty (y.rep.Equiv D[i₀].rep))) : ℕ) : ℂ) *
                D[i₀].rep.character g := by
          have hd : decide (Nonempty (x.rep.Equiv D[i₀].rep)) = true :=
            decide_eq_true ((hiff i₀).mpr rfl)
          rw [List.countP_cons, hd]
          simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring
        have hrest : ∑ i ∈ Finset.univ.erase i₀,
            ((List.countP (fun y => decide (Nonempty (y.rep.Equiv D[i].rep))) (x :: xs) : ℕ) : ℂ) *
              D[i].rep.character g =
            ∑ i ∈ Finset.univ.erase i₀,
              ((xs.countP (fun y => decide (Nonempty (y.rep.Equiv D[i].rep))) : ℕ) : ℂ) *
                D[i].rep.character g := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hd : decide (Nonempty (x.rep.Equiv D[i].rep)) = false :=
            decide_eq_false (fun h => hne ((hiff i).mp h))
          rw [List.countP_cons, hd]
          simp
        rw [hi₀, hrest]; ring
      exact hstep.symm
  let m (i : Fin D.length) : ℤ :=
    (L₁.countP (fun x => decide (Nonempty (x.rep.Equiv D[i].rep))) : ℤ) -
      (L₂.countP (fun x => decide (Nonempty (x.rep.Equiv D[i].rep))) : ℤ)
  have hχ_lin (g : G) : χ g = ∑ i : Fin D.length, (m i : ℂ) * D[i].rep.character g := by
    rw [hχ g, hsum_list L₁ (fun x hx => List.mem_append_left L₂ hx) g,
      hsum_list L₂ (fun x hx => List.mem_append_right L₁ hx) g, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [m, Int.cast_sub, Int.cast_natCast]
    ring
  have hip : (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g * χ g⁻¹ =
      ∑ i : Fin D.length, ((m i : ℤ) ^ 2 : ℂ) := by
    simp_rw [hχ_lin]
    have hexp (g : G) :
        (∑ i : Fin D.length, (m i : ℂ) * D[i].rep.character g) *
          (∑ j : Fin D.length, (m j : ℂ) * D[j].rep.character g⁻¹) =
        ∑ i : Fin D.length, ∑ j : Fin D.length,
          ((m i : ℂ) * (m j : ℂ)) * (D[i].rep.character g * D[j].rep.character g⁻¹) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : (∑ i : Fin D.length, ∑ g : G, ∑ j : Fin D.length,
          ((m i : ℂ) * (m j : ℂ)) * (D[i].rep.character g * D[j].rep.character g⁻¹)) =
        ∑ i : Fin D.length, ∑ j : Fin D.length, ∑ g : G,
          ((m i : ℂ) * (m j : ℂ)) * (D[i].rep.character g * D[j].rep.character g⁻¹) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have hterm (j : Fin D.length) :
        (Nat.card G : ℂ)⁻¹ * ∑ g : G,
          ((m i : ℂ) * (m j : ℂ)) * (D[i].rep.character g * D[j].rep.character g⁻¹) =
        if j = i then ((m i : ℤ) ^ 2 : ℂ) else 0 := by
      rw [← Finset.mul_sum, mul_left_comm, Representation.char_orthonormal]
      by_cases hji : j = i
      · subst hji
        simp only [show Nonempty (D[j].rep.Equiv D[j].rep) from ⟨Representation.Equiv.refl _⟩,
          ↓reduceIte]
        ring
      · have : IsEmpty (D[j].rep.Equiv D[i].rep) := huniq j i hji
        rw [ite_eq_right (fun h => ((not_nonempty_iff.mpr this) h).elim),
          ite_eq_right (fun h => (hji h).elim)]
        simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hip] at hnorm
  have hsum_int : ∑ i : Fin D.length, m i ^ 2 = 1 := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    exact hnorm
  have hex_nz : ∃ i₀ : Fin D.length, m i₀ ≠ 0 := by
    by_contra! hall
    have h0 : ∑ i : Fin D.length, m i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
    omega
  obtain ⟨i₀, hi₀_ne⟩ := hex_nz
  have hi₀_sq : m i₀ ^ 2 = 1 := by
    have hge1 : 1 ≤ m i₀ ^ 2 := by
      rcases Int.lt_trichotomy (m i₀) 0 with h | h | h
      · nlinarith
      · exact absurd h hi₀_ne
      · nlinarith
    have hle1 : m i₀ ^ 2 ≤ ∑ i : Fin D.length, m i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (m i)) (Finset.mem_univ i₀)
    omega
  have hother (j : Fin D.length) (hj : j ≠ i₀) : m j = 0 := by
    have hsum_rest : ∑ i ∈ Finset.univ.erase i₀, m i ^ 2 = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin D.length => m i ^ 2) (Finset.mem_univ i₀)
      omega
    have hj_sq : m j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (m i))).mp hsum_rest j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact sq_eq_zero_iff.mp hj_sq
  have hχ_eq_pm (g : G) : χ g = (m i₀ : ℂ) * D[i₀].rep.character g := by
    rw [hχ_lin g, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : ∑ i ∈ Finset.univ.erase i₀, (m i : ℂ) * D[i].rep.character g = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hother i (Finset.mem_erase.mp hi).1]
    rw [h0, add_zero]
  have hm_eq_one : m i₀ = 1 := by
    have h1 := hχ_eq_pm 1
    rw [Representation.char_one] at h1
    have hm_pm : m i₀ = 1 ∨ m i₀ = -1 := sq_eq_one_iff.mp hi₀_sq
    rcases hm_pm with hm_pos | hm_neg
    · exact hm_pos
    · exfalso
      rw [hm_neg] at h1
      have hre : (χ 1).re = -((Module.finrank ℂ D[i₀].carrier : ℕ) : ℝ) := by
        rw [h1]; simp
      linarith [hpos, show (0 : ℝ) ≤ (Module.finrank ℂ D[i₀].carrier : ℕ) by positivity]
  refine ⟨D[i₀], fun g => ?_⟩
  rw [hχ_eq_pm g, hm_eq_one, Int.cast_one, one_mul]

lemma irred_char_conv {G : Type} [Group G] [Fintype G]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (g : G) :
    ∑ h : G, starRingEnd ℂ (ρ.character h) * starRingEnd ℂ (ρ.character (h⁻¹ * g)) =
      ((Nat.card G : ℂ) / (Module.finrank ℂ V : ℂ)) * starRingEnd ℂ (ρ.character g) := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let Q : V →ₗ[ℂ] V := ∑ h : G, ρ.character h • ρ h⁻¹
  have hQ_int : ∀ x : G, Q ∘ₗ ρ x = ρ x ∘ₗ Q := by
    intro x
    ext v
    simp only [Q, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    let e := (Equiv.mulRight x⁻¹).trans (Equiv.mulLeft x)
    refine (Fintype.sum_equiv e
      (fun h => ρ.character h • (ρ x) ((ρ h⁻¹) v))
      (fun h => ρ.character h • (ρ h⁻¹) (ρ x v)) fun h => ?_).symm
    have hch : ρ.character (e h) = ρ.character h := by
      dsimp only [e, Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft]
      rw [← mul_assoc]
      exact ρ.char_conj h x
    have hact : (ρ (e h)⁻¹) (ρ x v) = (ρ x) ((ρ h⁻¹) v) := by
      have hh : (e h)⁻¹ * x = x * h⁻¹ := by
        dsimp only [e, Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft]; group
      calc (ρ (e h)⁻¹) (ρ x v) = (ρ ((e h)⁻¹ * x)) v := by rw [map_mul]; rfl
        _ = (ρ (x * h⁻¹)) v := by rw [hh]
        _ = (ρ x) ((ρ h⁻¹) v) := by rw [map_mul]; rfl
    rw [hch, hact]
  let Q_hom : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := Q
      isIntertwining' := hQ_int }
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).surjective
      Q_hom
  have hQ_eq : Q = c • LinearMap.id := by
    rw [Algebra.algebraMap_eq_smul_one] at hc
    exact (congrArg Representation.IntertwiningMap.toLinearMap hc).symm
  have hV_nt : Nontrivial V := by
    have : Nontrivial (Subrepresentation ρ) := inferInstance
    obtain ⟨A, B, hAB⟩ := exists_pair_ne (Subrepresentation ρ)
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hAB
    ext x
    simp [Subsingleton.elim x 0]
  have hdim_ne : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have htrQ_lhs : LinearMap.trace ℂ V Q = (Nat.card G : ℂ) := by
    have hsum_tr : LinearMap.trace ℂ V Q = ∑ h : G, ρ.character h * ρ.character h⁻¹ := by
      simp only [Q, map_sum, LinearMap.map_smul, smul_eq_mul]
      rfl
    rw [hsum_tr]
    have h1 := Representation.char_orthonormal ρ ρ
    simp only [show Nonempty (ρ.Equiv ρ) from ⟨Representation.Equiv.refl _⟩, ↓reduceIte] at h1
    have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have h3 := congrArg (fun z : ℂ => (Nat.card G : ℂ) * z) h1
    rw [← mul_assoc, mul_inv_cancel₀ hG_ne, one_mul, mul_one] at h3
    exact h3
  have htrQ_rhs : LinearMap.trace ℂ V Q = c * (Module.finrank ℂ V : ℂ) := by
    rw [hQ_eq, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul]
  have hc_eq : c = (Nat.card G : ℂ) / (Module.finrank ℂ V : ℂ) :=
    eq_div_of_mul_eq hdim_ne (htrQ_rhs.symm.trans htrQ_lhs)
  have hconv_unconj : ∑ h : G, ρ.character h * ρ.character (h⁻¹ * g) =
      ((Nat.card G : ℂ) / (Module.finrank ℂ V : ℂ)) * ρ.character g := by
    have hcomp : Q ∘ₗ ρ g = ∑ h : G, ρ.character h • (ρ h⁻¹ ∘ₗ ρ g) := by
      ext v; simp [Q, LinearMap.sum_apply, Finset.sum_apply]
    have hL : LinearMap.trace ℂ V (Q ∘ₗ ρ g) = ∑ h : G, ρ.character h * ρ.character (h⁻¹ * g) := by
      rw [hcomp, map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul]
      congr 1
      change LinearMap.trace ℂ V (ρ h⁻¹ ∘ₗ ρ g) = ρ.character (h⁻¹ * g)
      rw [show ρ h⁻¹ ∘ₗ ρ g = ρ (h⁻¹ * g) from (ρ.map_mul h⁻¹ g).symm]
      rfl
    have hR : LinearMap.trace ℂ V (Q ∘ₗ ρ g) =
        ((Nat.card G : ℂ) / (Module.finrank ℂ V : ℂ)) * ρ.character g := by
      rw [hQ_eq, ← hc_eq, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.map_smul, smul_eq_mul]
      rfl
    exact hL.symm.trans hR
  have hconj := congrArg (starRingEnd ℂ) hconv_unconj
  rw [map_sum, map_mul, map_div₀, Complex.conj_natCast, Complex.conj_natCast] at hconj
  refine (Finset.sum_congr rfl fun h _ => (map_mul _ _ _).symm).trans hconj

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_conv {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] {θ : K₂ˣ →* ℂˣ} (hreg : IsRegularDepth0Char v₀ K₂ θ)
    (M : GL (Fin 2) (New.ResField v₀)) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    ∑ H : GL (Fin 2) (New.ResField v₀),
      starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ H) *
        starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ (H⁻¹ * M)) =
      ((Nat.card (GL (Fin 2) (New.ResField v₀)) : ℂ) / ((v₀.q : ℂ) - 1)) *
        starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ M) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  let _ : Fintype k := Fintype.ofFinite k
  let G := GL (Fin 2) k
  obtain ⟨ψ, a0, ha0⟩ := exists_nontrivial_addChar v₀
  let V₁ := indRep (cuspSubgroup k) (cuspChar θ ψ)
  let V₂ := indRep (k2Subgroup v₀ K₂ hreg.1) (θ.comp (k2UnitsEquiv v₀ K₂ hreg.1).symm.toMonoidHom)
  have : FiniteDimensional ℂ (IndSpace (cuspSubgroup k) (cuspChar θ ψ)) :=
    Module.Finite.of_basis (indSpaceBasis (cuspSubgroup k) (cuspChar θ ψ))
  have : FiniteDimensional ℂ (IndSpace (k2Subgroup v₀ K₂ hreg.1)
      (θ.comp (k2UnitsEquiv v₀ K₂ hreg.1).symm.toMonoidHom)) :=
    Module.Finite.of_basis (indSpaceBasis (k2Subgroup v₀ K₂ hreg.1)
      (θ.comp (k2UnitsEquiv v₀ K₂ hreg.1).symm.toMonoidHom))
  obtain ⟨L₁, hL₁⟩ := rep_decomp (Module.finrank ℂ _) V₁ rfl
  obtain ⟨L₂, hL₂⟩ := rep_decomp (Module.finrank ℂ _) V₂ rfl
  let χ : G → ℂ := depth0CuspidalChar v₀ K₂ θ
  have hχ_eq (N : G) : χ N = (L₁.map fun d => d.rep.character N).sum -
      (L₂.map fun d => d.rep.character N).sum := by
    rw [← hL₁ N, ← hL₂ N]
    exact (depth0CuspidalChar_eq_cusp_sub_k2 hreg.1 θ ψ ha0 N).symm
  have hnorm : (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g * χ g⁻¹ = 1 := by
    have h1 := depth0CuspidalChar_norm_sq_sum v₀ K₂ θ hreg
    rw [tsum_fintype] at h1
    have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    change (Nat.card G : ℂ)⁻¹ * ∑ g : G, depth0CuspidalChar v₀ K₂ θ g * depth0CuspidalChar v₀ K₂ θ g⁻¹ = 1
    rw [h1, inv_mul_cancel₀ hG_ne]
  have hpos : 0 < (χ 1).re := by
    have h1 : χ 1 = (v₀.q : ℂ) - 1 := depth0CuspidalChar_one v₀ K₂ θ
    rw [h1]
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
    have hq2 : (2 : ℝ) ≤ (v₀.q : ℝ) := by exact_mod_cast v₀.one_lt_q
    linarith
  obtain ⟨d, hd⟩ := virtual_char_eq_irred_of_norm_one L₁ L₂ hχ_eq hnorm hpos
  have hdim_d : (Module.finrank ℂ d.carrier : ℂ) = (v₀.q : ℂ) - 1 := by
    have h1 : d.rep.character 1 = (Module.finrank ℂ d.carrier : ℂ) := d.rep.char_one
    rw [← hd 1] at h1
    dsimp only [χ] at h1
    rw [depth0CuspidalChar_one v₀ K₂ θ] at h1
    exact h1.symm
  have hconv := irred_char_conv d.rep M
  simp_rw [← hd] at hconv
  rw [hdim_d] at hconv
  exact hconv

omit [NumberField.IsTotallyReal F] in
lemma mem_localIntGL_iff_exists_lift {v₀ : New.FinPlace F}
    {g : GL (Fin 2) (New.LocField v₀)} :
    g ∈ New.localIntGL (Fin 2) v₀ ↔
      ∃ M : GL (Fin 2) (New.LocInt v₀),
        Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M = g := by
  constructor
  · intro hg
    rw [New.mem_intGL] at hg
    let M₀ : Matrix (Fin 2) (Fin 2) (New.LocInt v₀) := fun i j => ⟨g.val i j, hg.1 i j⟩
    let N₀ : Matrix (Fin 2) (Fin 2) (New.LocInt v₀) := fun i j => ⟨g⁻¹.val i j, hg.2 i j⟩
    have hMN : M₀ * N₀ = 1 := by
      refine Matrix.ext fun i j => Subtype.ext ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simpa [M₀, N₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrFun (congrFun (Units.mul_inv g) i) j
    have hNM : N₀ * M₀ = 1 := by
      refine Matrix.ext fun i j => Subtype.ext ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simpa [M₀, N₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrFun (congrFun (Units.inv_mul g) i) j
    refine ⟨⟨M₀, N₀, hMN, hNM⟩, Units.ext rfl⟩
  · rintro ⟨M, rfl⟩
    exact ⟨M, rfl⟩

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_eval_int {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) (M : GL (Fin 2) (New.LocInt v₀)) :
    localGL2Depth0TestFn v₀ K₂ θ
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M) =
      starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ
        (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (New.LocInt v₀)) M)) := by
  have hex : ∃ M' : GL (Fin 2) (New.LocInt v₀),
      Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M' =
        Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M := ⟨M, rfl⟩
  simp only [localGL2Depth0TestFn, hex, ↓reduceDIte]
  have hinj : Function.Injective (Matrix.GeneralLinearGroup.map
      (algebraMap (New.LocInt v₀) (New.LocField v₀)) :
      GL (Fin 2) (New.LocInt v₀) → GL (Fin 2) (New.LocField v₀)) := by
    intro A B h
    apply Units.ext
    refine Matrix.ext fun i j => Subtype.ext ?_
    exact congrArg (fun X : GL (Fin 2) (New.LocField v₀) => (X : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) i j) h
  rw [hinj hex.choose_spec]

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_c_ne_zero (v₀ : New.FinPlace F) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (((v₀.q : ℂ) - 1) / (Nat.card (GL (Fin 2) (New.ResField v₀)) : ℂ)) ≠ 0 := by
  have hnum : (v₀.q : ℂ) - 1 ≠ 0 := by
    intro h0
    have hq1 : (v₀.q : ℝ) = 1 := by exact_mod_cast sub_eq_zero.mp h0
    linarith [show (2 : ℝ) ≤ v₀.q by exact_mod_cast v₀.one_lt_q]
  have hden : (Nat.card (GL (Fin 2) (New.ResField v₀)) : ℂ) ≠ 0 := by
    have : Finite (GL (Fin 2) (New.ResField v₀)) := inferInstance
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact div_ne_zero hnum hden

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_one_ne_zero (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) :
    localGL2Depth0TestFn v₀ K₂ θ 1 ≠ 0 := by
  have h1 : (1 : GL (Fin 2) (New.LocField v₀)) =
      Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) 1 :=
    (map_one _).symm
  rw [h1, localGL2Depth0TestFn_eval_int, map_one, depth0CuspidalChar_one, map_sub,
    Complex.conj_natCast, map_one]
  intro h0
  have hq1 : (v₀.q : ℝ) = 1 := by exact_mod_cast sub_eq_zero.mp h0
  linarith [show (2 : ℝ) ≤ v₀.q by exact_mod_cast v₀.one_lt_q]

end Lib.HilbertGalois.LCO
