module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.Adelic.Hecke.ClassSums
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ArtinReciprocity
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.Quaternion.Existence
import Lib.HilbertGalois.Quaternion.QuadraticNorm
import Lib.HilbertGalois.Quaternion.WeakApprox
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Existence of global quaternion algebras with prescribed ramification

Proves `exists_quatAlg_with_ramification` for any prescribed even-cardinality ramification
`(S_inf, S_fin)` and derives the three Shimura/Jacquet–Langlands quaternion algebras:
* `exists_definite_quatAlg_of_even_finrank` (`D_∞`),
* `exists_indefinite_quatAlg_of_odd_finrank` (`D₁`),
* `exists_indefinite_quatAlg_ramAt_one_finPlace` (`D_{v₀}`).
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_quatAlg_with_ramification_type0 {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (S_inf : Finset (InfinitePlace F))
    (S_fin : Finset (New.FinPlace F)) (heven : Even (S_inf.card + S_fin.card)) :
    ∃ D : QuatAlg F,
      D.ramInfPlaces = (S_inf : Set (InfinitePlace F)) ∧
      D.ramFinPlaces = (S_fin : Set (New.FinPlace F)) := by
  classical
  by_cases h_empty : S_inf = ∅ ∧ S_fin = ∅
  · refine ⟨⟨1, 1, one_ne_zero, one_ne_zero⟩,
      by ext τ; simp [QuatAlg.ramInfPlaces, QuatAlg.isSplitAtInfPlace_iff, h_empty.1],
      by ext v; simp only [QuatAlg.ramFinPlaces, QuatAlg.isSplitAtFinPlace_iff, map_one, one_mul,
        Set.mem_ofPred_eq, h_empty.2, Finset.coe_empty, Set.mem_empty_iff_false, iff_false, not_not]
         exact ⟨1, 0, by simp⟩⟩
  obtain ⟨a, ha_inf, ha_fin⟩ := exists_a_ram_params F S_inf S_fin
  have ha_fin_nsq : ∀ v ∈ S_fin, ¬ IsSquare (algebraMap F (New.LocField v) a.val) :=
    fun v hv ↦ not_isSquare_of_v_sub_uniformizer_lt v (ha_fin v hv)
  have hna : ¬ IsSquare a.val := by
    rintro ⟨u, hu⟩
    rcases not_and_or.mp h_empty with hne | hne
    · obtain ⟨τ, hτ⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hneg := (ha_inf τ).mpr hτ
      have hsq : 0 ≤ realEmb τ a.val := by rw [hu, map_mul]; exact mul_self_nonneg _
      linarith
    · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hne
      exact ha_fin_nsq v hv ⟨algebraMap F (New.LocField v) u, by rw [hu, map_mul]⟩
  obtain ⟨L, α, hα0, hL_rank, hL_gal, hL_cyc, hL_span, hL_norm⟩ := quadExt_facts hna
  let _ : FiniteDimensional F L := .of_finrank_pos (by omega)
  let _ : NumberField L := .of_module_finite F L
  obtain ⟨χ₀, hχ₀⟩ := New.exists_isProGalois_ker_of_isCyclic (K := F) (L := L) hL_cyc
  have hχ₀_index : (New.QZChar.ker χ₀).index = 2 :=
    (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω/F)) (L := L)).right.trans hL_rank
  have hχ₀_sq (u : TopologicalAbelianization Gal(New.Ω/F)) : (New.QZChar.abelianLift χ₀ u) ^ 2 = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    rw [New.QZChar.abelianLift_mk, ← New.QZChar.toHom_apply, ← map_pow]
    have hfin : Finite (Gal(New.Ω/F) ⧸ New.QZChar.ker χ₀) :=
      Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card, hχ₀_index]; decide)
    let _ := Fintype.ofFinite (Gal(New.Ω/F) ⧸ New.QZChar.ker χ₀)
    have hcard : Fintype.card (Gal(New.Ω/F) ⧸ New.QZChar.ker χ₀) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hχ₀_index]
    have hpow : g ^ 2 ∈ New.QZChar.ker χ₀ := by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard]; exact pow_card_eq_one
    exact hpow
  have h_conj_ne (c : Gal(New.Ω/F)) (j : New.Ω →+* ℂ) (hj : ∀ x : New.Ω, j (c • x) = star (j x))
      (hτ : InfinitePlace.mk (j.comp (algebraMap F New.Ω)) ∈ S_inf) : χ₀.val c ≠ 0 := by
    intro h0
    have hsub := (New.eq_fixingSubgroup_of_isProGalois (V := New.QZChar.ker χ₀) (Γ := Gal(New.Ω/F)) (L := L)).1
    rw [Subgroup.ext_iff] at hsub
    have hnonneg := nonneg_realEmb_of_conj_fix hj hα0
      (mem_fixingSubgroup_iff Gal(New.Ω/F) |>.mp ((hsub c).mp h0) (α : New.Ω) ⟨α, rfl⟩)
    have hneg := (ha_inf _).mpr hτ; linarith
  obtain ⟨x₀, hx₀_inf, hx₀_art⟩ : ∃ x₀ : Fˣ,
      (∀ τ : InfinitePlace F, realEmb τ x₀.val < 0 ↔ τ ∈ S_inf) ∧
      (New.QZChar.abelianLift χ₀ (New.artinMap Gal(New.Ω/F) (New.principalIdele x₀)) = 1 ↔ Even S_inf.card) := by
    by_cases h_univ : S_inf = Finset.univ
    · refine ⟨-1, fun τ ↦ by simp [h_univ], ?_⟩
      rw [New.abelianLift_artinMap_principalIdele_eq_one_iff
        (fun c ⟨j, hj⟩ ↦ h_conj_ne c j hj (h_univ ▸ Finset.mem_univ _)) (-1)]
      exact pos_norm_rat_iff_even_neg (-1 : Fˣ).ne_zero (fun τ ↦ by simp [h_univ])
    · obtain ⟨t, ht⟩ := exists_units_neg_iff_mem_realEmb F (Finset.univ \ S_inf)
      have hnt : ¬ IsSquare t.val := by
        obtain ⟨τ₀, hτ₀⟩ := Finset.ne_empty_iff_nonempty.mp fun he ↦ h_univ
          (Finset.eq_univ_iff_forall.mpr fun τ ↦ by by_contra h'; exact Finset.notMem_empty τ (he ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h'⟩))
        have hneg := (ht τ₀).mpr hτ₀
        rintro ⟨u, hu⟩; have : 0 ≤ realEmb τ₀ t.val := by rw [hu, map_mul]; exact mul_self_nonneg _
        linarith
      obtain ⟨M, β, hβ0, hM_rank, hM_gal, _, _, hM_norm⟩ := quadExt_facts hnt
      let _ : FiniteDimensional F M := .of_finrank_pos (by omega); let _ : NumberField M := .of_module_finite F M
      let βu : Mˣ := Units.mk0 β fun h0 ↦ t.ne_zero ((algebraMap F New.Ω).injective
        (by rw [← hβ0, show (β : New.Ω) = 0 from congrArg Subtype.val h0, zero_pow two_ne_zero, map_zero]))
      have h_norm_eq : βu.map (Algebra.norm F) = -t := by
        have h1 := hM_norm 0 1
        rw [Units.ext_iff, Units.coe_map, Units.val_neg]
        simpa [βu] using h1
      let res : Gal(New.Ω/M) →ₜ* Gal(New.Ω/F) :=
        ⟨AlgEquiv.restrictScalarsHom F, New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl⟩
      let χ₀M : New.QZChar Gal(New.Ω/M) := New.QZChar.comap res χ₀
      have h_allM : ∀ c : Gal(New.Ω/M), New.IsComplexConj c → χ₀M.val c ≠ 0 := by
        rintro c ⟨j, hj⟩
        have hnonneg := nonneg_realEmb_of_conj_fix (F := F) (c := res c) hj hβ0 (c.commutes β)
        refine h_conj_ne (res c) j hj (by_contra fun hnot ↦ ?_)
        have hneg := (ht _).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩); linarith
      have hx_neg (τ : InfinitePlace F) : realEmb τ (-t : F) < 0 ↔ τ ∈ S_inf := by
        simp only [map_neg, neg_lt_zero]
        rw [← not_iff_not, not_lt, le_iff_lt_or_eq, or_iff_left ((map_ne_zero _).mpr t.ne_zero), ht]; simp
      refine ⟨-t, hx_neg, ?_⟩
      obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/M) (New.principalIdele βu))
      have h_art_norm : New.artinMap Gal(New.Ω/F) (New.principalIdele (-t)) = (res g' : _) := by
        rw [← h_norm_eq, ← New.map_adeleNorm_principalIdele]
        exact New.artinMap_map_adeleNorm hg'.symm (RingHom.id New.Ω)
          (fun x ↦ (IsScalarTower.algebraMap_apply F M New.Ω x).symm) fun _ ↦ rfl
      have h_lift_eq : New.QZChar.abelianLift χ₀ (New.artinMap Gal(New.Ω/F) (New.principalIdele (-t))) =
          New.QZChar.abelianLift χ₀M (New.artinMap Gal(New.Ω/M) (New.principalIdele βu)) := by
        rw [h_art_norm, ← hg', New.QZChar.abelianLift_mk, New.QZChar.abelianLift_mk]; rfl
      rw [h_lift_eq, New.abelianLift_artinMap_principalIdele_eq_one_iff h_allM βu,
        show Algebra.norm ℚ (βu : M) = Algebra.norm ℚ (-t : F) by
          rw [← Algebra.norm_norm (R := ℚ) (S := F) (A := M) (a := (βu : M))]
          exact congrArg (Algebra.norm ℚ) (congrArg Units.val h_norm_eq)]
      exact pos_norm_rat_iff_even_neg (-t : Fˣ).ne_zero hx_neg
  have h_loc_ne (v : New.FinPlace F) (hv : v ∈ S_fin) :
      ∃ bv : (New.LocField v)ˣ, New.QZChar.abelianLift χ₀ (New.artinAt Gal(New.Ω/F) v bv) ≠ 1 := by
    by_contra! htriv
    have hdec := (v.isPlaceOver_placeOver.artinAt_trivial_iff_decompGroup_le χ₀).mp htriv
    obtain ⟨p, hp_prime, h_alg, j, ⟨hj⟩⟩ := v.isPlaceOver_placeOver.exists_isCompletionEmb Gal(New.Ω/F)
    have hj_fix : j (α : New.Ω) ∈ FixedPoints.subsemiring (PadicAlgCl p)
        (New.decompGroup Gal(New.Ω/F) (New.placeOver v)) := fun g ↦ by
      rw [← hj.equivariant]
      have hsub := (New.eq_fixingSubgroup_of_isProGalois (V := New.QZChar.ker χ₀) (Γ := Gal(New.Ω/F)) (L := L)).1
      rw [Subgroup.ext_iff] at hsub
      exact congrArg j ((mem_fixingSubgroup_iff Gal(New.Ω/F)).mp ((hsub g.1).mp (hdec g.2)) (α : New.Ω) ⟨α, rfl⟩)
    let u : New.LocField v := hj.ringEquivFixedPoints.symm ⟨j (α : New.Ω), hj_fix⟩
    have hu_sq : u ^ 2 = algebraMap F (New.LocField v) a.val :=
      (algebraMap (New.LocField v) (PadicAlgCl p)).injective (by
        have h_emb : algebraMap (New.LocField v) (PadicAlgCl p) u = j (α : New.Ω) :=
          congrArg Subtype.val (hj.ringEquivFixedPoints.apply_symm_apply _)
        rw [map_pow, h_emb, ← map_pow, hα0, hj.map_algebraMap])
    exact ha_fin_nsq v hv ⟨u, by rw [← sq, hu_sq]⟩
  choose bv hbv using h_loc_ne
  let bv' (v : New.FinPlace F) : (New.LocField v)ˣ := if hv : v ∈ S_fin then bv v hv else 1
  let z : (New.𝔸f F)ˣ := ∏ v ∈ S_fin, New.locIdele v (bv' v)
  have hz_at (w : New.FinPlace F) : New.ideleAt w z = if w ∈ S_fin then bv' w else 1 :=
    New.ideleAt_prod_locIdele S_fin bv'
  have hz_art : New.QZChar.abelianLift χ₀ (New.artinMap Gal(New.Ω/F) z) = 1 ↔ Even S_fin.card := by
    have hprod : New.QZChar.abelianLift χ₀ (New.artinMap Gal(New.Ω/F) z) =
        ∏ w ∈ S_fin, New.QZChar.abelianLift χ₀ (New.artinAt Gal(New.Ω/F) w (bv' w)) := by
      rw [New.abelianLift_artinMap_eq_finprod]
      refine (finprod_eq_prod_of_mulSupport_subset _ (s := S_fin) fun w hw ↦ by
        by_contra hnot; have hnot' : w ∉ S_fin := hnot; simp [hz_at w, hnot'] at hw).trans
        (Finset.prod_congr rfl fun w hw ↦ by simp [hz_at w, hw])
    have hz_art' : ∀ T : Finset (New.FinPlace F),
        (∀ v ∈ T, New.QZChar.abelianLift χ₀ (New.artinAt Gal(New.Ω/F) v (bv' v)) ≠ 1) →
        (∏ w ∈ T, New.QZChar.abelianLift χ₀ (New.artinAt Gal(New.Ω/F) w (bv' w)) = 1 ↔ Even T.card) := by
      intro T hT; induction T using Finset.induction with
      | empty => simp
      | @insert w S hw ih =>
        rw [Finset.prod_insert hw, Finset.card_insert_of_notMem hw, Nat.even_add_one,
          qz_sq_eq_one_mul_iff (hχ₀_sq _) (by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun v _ ↦ hχ₀_sq _)]
        simp only [hT w (Finset.mem_insert_self w S), false_iff]
        exact (ih fun v hv ↦ hT v (Finset.mem_insert_of_mem hv)).not
    rw [hprod]
    exact hz_art' S_fin fun v hv ↦ by simp only [bv', hv, ↓reduceDIte]; exact hbv v hv
  have h_art_prod : New.QZChar.abelianLift χ₀ (New.artinMap Gal(New.Ω/F) (New.principalIdele x₀ * z)) = 1 := by
    rw [map_mul, map_mul, qz_sq_eq_one_mul_iff (hχ₀_sq _) (hχ₀_sq _), hx₀_art, hz_art]; exact Nat.even_add.mp heven
  obtain ⟨p, y, hp_pos, h_idele⟩ :=
    (New.abelianLift_artinMap_eq_one_iff (K := F) (L := L) χ₀ (New.principalIdele x₀ * z)).mp h_art_prod
  let b : Fˣ := x₀ * p⁻¹
  have hb_idele : New.principalIdele b = z⁻¹ * Units.map (New.adeleNorm F L) y :=
    eq_inv_mul_iff_mul_eq.mpr (by
      calc z * New.principalIdele b = (New.principalIdele x₀ * z) * (New.principalIdele p)⁻¹ := by
            rw [show b = x₀ * p⁻¹ from rfl, map_mul, map_inv]; simp [mul_comm, mul_left_comm, mul_assoc]
        _ = Units.map (New.adeleNorm F L) y := by rw [h_idele, mul_comm (New.principalIdele p), mul_inv_cancel_right])
  refine ⟨⟨a.val, b.val, a.ne_zero, b.ne_zero⟩, ?_, ?_⟩
  · ext τ
    simp only [QuatAlg.ramInfPlaces, QuatAlg.isSplitAtInfPlace_iff, Set.mem_ofPred_eq, Finset.mem_coe, not_or, not_lt]
    have hpτ : 0 < realEmb τ p.val := hp_pos (realEmb τ)
    have hbτ : realEmb τ b.val < 0 ↔ τ ∈ S_inf := by
      simp only [b, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, mul_inv_lt_iff₀ hpτ, zero_mul, hx₀_inf]
    exact ⟨fun ⟨_, hble⟩ ↦ hbτ.mp (lt_of_le_of_ne hble ((map_ne_zero _).mpr b.ne_zero)),
      fun hτ ↦ ⟨((ha_inf τ).mpr hτ).le, (hbτ.mpr hτ).le⟩⟩
  · ext w; simp only [QuatAlg.ramFinPlaces, Set.mem_ofPred_eq, Finset.mem_coe]
    by_cases hw : w ∈ S_fin
    · simp only [hw, iff_true]; intro hsplit
      obtain ⟨x1, y1, hconic⟩ := (QuatAlg.isSplitAtFinPlace_iff _ w).mp hsplit
      obtain ⟨u, v, huv⟩ := norm_eq_of_conic_of_not_isSquare (ha_fin_nsq w hw) hconic
      have h_clos : (New.ideleAt w (New.principalIdele b) : New.LocField w) ∈
          closure (Set.range fun q : L ↦ algebraMap F (New.LocField w) (Algebra.norm F q)) :=
        norm_mem_closure_range hL_norm w u v (b := b.val) huv
      have h_art_1 : New.QZChar.abelianLift χ₀
          (New.artinAt Gal(New.Ω/F) w (New.ideleAt w (New.principalIdele b))) = 1 :=
        New.abelianLift_artinAt_eq_one_of_mem_closure (L := L) (χ := χ₀) h_clos
      have hy_1 : New.QZChar.abelianLift χ₀
          (New.artinAt Gal(New.Ω/F) w (New.ideleAt w (Units.map (New.adeleNorm F L) y))) = 1 :=
        New.abelianLift_artinAt_eq_one_of_mem_closure (L := L) (χ := χ₀) New.adeleNorm_mem_closure
      have h_art_ne : New.QZChar.abelianLift χ₀
          (New.artinAt Gal(New.Ω/F) w (New.ideleAt w (New.principalIdele b))) ≠ 1 := by
        simp only [hb_idele, map_mul, map_inv, hz_at w, hw, ↓reduceIte, hy_1, mul_one, inv_ne_one]
        simpa [bv', hw] using hbv w hw
      exact h_art_ne h_art_1
    · simp only [hw, iff_false, not_not, QuatAlg.isSplitAtFinPlace_iff]
      by_cases hsq : IsSquare (algebraMap F (New.LocField w) a.val)
      · exact conic_of_isSquare ((map_ne_zero _).mpr a.ne_zero) hsq
      · let S_w : Subgroup (New.LocField w)ˣ :=
          { carrier := {b' | ∃ u v : New.LocField w, u ^ 2 - algebraMap F (New.LocField w) a.val * v ^ 2 = b'}
            mul_mem' := by rintro _ _ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩; refine ⟨u₁ * u₂ + algebraMap F (New.LocField w) a.val * v₁ * v₂, u₁ * v₂ + u₂ * v₁, ?_⟩; rw [Units.val_mul, ← h₁, ← h₂]; ring
            one_mem' := ⟨1, 0, by simp⟩
            inv_mem' := by
              rintro b' ⟨u, v, h⟩; refine ⟨u / b', -v / b', ?_⟩; rw [Units.val_inv_eq_inv_val]
              calc (u / (b' : New.LocField w)) ^ 2 - algebraMap F (New.LocField w) a.val * (-v / b') ^ 2
                  = (u ^ 2 - algebraMap F (New.LocField w) a.val * v ^ 2) / (b' : New.LocField w) ^ 2 := by ring
                _ = (b' : New.LocField w) / (b' : New.LocField w) ^ 2 := by rw [h]
                _ = (b' : New.LocField w)⁻¹ := by rw [sq, div_mul_cancel_left₀ b'.ne_zero] }
        have hSw_closed : IsClosed (S_w : Set (New.LocField w)ˣ) :=
          S_w.isClosed_of_isOpen (New.isOpen_of_forall_pow_mem two_ne_zero fun q ↦ ⟨q.val, 0, by simp⟩)
        have h_clos : (New.ideleAt w (New.principalIdele b) : New.LocField w) ∈
            closure (Set.range fun q : L ↦ algebraMap F (New.LocField w) (Algebra.norm F q)) := by
          have h_at : New.ideleAt w (New.principalIdele b) = New.ideleAt w (Units.map (New.adeleNorm F L) y) := by
            rw [hb_idele, map_mul, map_inv, hz_at w, ite_eq_right (fun h ↦ absurd h hw), inv_one, one_mul]
          rw [(congrArg Units.val h_at).trans rfl]; exact New.adeleNorm_mem_closure
        have hsub : Units.val ⁻¹' Set.range (fun q : L ↦ algebraMap F (New.LocField w) (Algebra.norm F q)) ⊆
            (S_w : Set (New.LocField w)ˣ) := by
          rintro u ⟨q, hq⟩; obtain ⟨c, d, rfl⟩ := hL_span q; dsimp only at hq
          exact ⟨algebraMap F (New.LocField w) c, algebraMap F (New.LocField w) d,
            by rw [← hq, hL_norm, map_sub, map_pow, map_mul, map_pow]⟩
        have hcl := closure_mono hsub (Units.isOpenMap_val.preimage_closure_subset_closure_preimage h_clos)
        rw [hSw_closed.closure_eq] at hcl
        obtain ⟨u, v, huv⟩ := hcl
        exact conic_of_norm_eq ((map_ne_zero _).mpr a.ne_zero) ((map_ne_zero _).mpr b.ne_zero) two_ne_zero huv

/-- **Existence of global quaternion algebras with prescribed ramification**: given any finite sets
`S_∞` of real places and `S_f` of finite places with `Even (S_∞.card + S_f.card)`, there exists
`D : QuatAlg F` ramified at precisely `S_∞` and `S_f`. -/
theorem exists_quatAlg_with_ramification (S_inf : Finset (InfinitePlace F))
    (S_fin : Finset (New.FinPlace F)) (heven : Even (S_inf.card + S_fin.card)) :
    ∃ D : QuatAlg F,
      D.ramInfPlaces = (S_inf : Set (InfinitePlace F)) ∧
      D.ramFinPlaces = (S_fin : Set (New.FinPlace F)) := by
  let ι : F →ₐ[ℚ] New.Ω := IsAlgClosed.lift
  let F₀ : Type := ↥ι.fieldRange
  let eₐ : F ≃ₐ[ℚ] F₀ := ι.equivFieldRange
  let e : F ≃+* F₀ := eₐ.toRingEquiv
  let _ : FiniteDimensional ℚ F₀ := eₐ.toLinearEquiv.finiteDimensional
  let _ : NumberField F₀ := {}
  let _ : NumberField.IsTotallyReal F₀ := ⟨fun φ ↦ by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]; ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp <| InfinitePlace.isReal_mk_iff.mp <|
      NumberField.IsTotallyReal.isReal (InfinitePlace.mk (φ.embedding.comp e.toRingHom))) y⟩
  let eInf : InfinitePlace F ≃ InfinitePlace F₀ :=
    ⟨fun τ ↦ τ.comap e.symm.toRingHom, fun τ₀ ↦ τ₀.comap e.toRingHom,
      fun _ ↦ by ext x; simp, fun _ ↦ by ext x; simp⟩
  let eFin : New.FinPlace F ≃ New.FinPlace F₀ :=
    ⟨fun v ↦ New.FinPlace.comap e.symm.toRingHom v, fun v₀ ↦ New.FinPlace.comap e.toRingHom v₀,
      fun v ↦ IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
        change (let _ := e.symm.toRingHom.toAlgebra; algebraMap (𝓞 F₀) (𝓞 F)
          (let _ := e.toRingHom.toAlgebra; algebraMap (𝓞 F) (𝓞 F₀) x)) ∈ v.asIdeal ↔ x ∈ v.asIdeal
        rw [show (let _ := e.symm.toRingHom.toAlgebra; algebraMap (𝓞 F₀) (𝓞 F)
          (let _ := e.toRingHom.toAlgebra; algebraMap (𝓞 F) (𝓞 F₀) x)) = x from
            Subtype.ext (by change e.symm (e x.1) = x.1; simp)]),
      fun v₀ ↦ IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
        change (let _ := e.toRingHom.toAlgebra; algebraMap (𝓞 F) (𝓞 F₀)
          (let _ := e.symm.toRingHom.toAlgebra; algebraMap (𝓞 F₀) (𝓞 F) x)) ∈ v₀.asIdeal ↔ x ∈ v₀.asIdeal
        rw [show (let _ := e.toRingHom.toAlgebra; algebraMap (𝓞 F) (𝓞 F₀)
          (let _ := e.symm.toRingHom.toAlgebra; algebraMap (𝓞 F₀) (𝓞 F) x)) = x from
            Subtype.ext (by change e (e.symm x.1) = x.1; simp)])⟩
  obtain ⟨D₀, hinf₀, hfin₀⟩ := exists_quatAlg_with_ramification_type0
    (S_inf.map eInf.toEmbedding) (S_fin.map eFin.toEmbedding) (by simpa using heven)
  let D : QuatAlg F := ⟨e.symm D₀.a, e.symm D₀.b, (map_ne_zero _).mpr D₀.ha, (map_ne_zero _).mpr D₀.hb⟩
  have hreal_eq (τ : InfinitePlace F) (x : F₀) : realEmb τ (e.symm x) = realEmb (eInf τ) x := by
    have hcomap : (eInf τ).comap e.toRingHom = τ := eInf.left_inv τ
    have hcomp : ((eInf τ).comap e.toRingHom).embedding (e.symm x) = (eInf τ).embedding x := by
      simpa using RingHom.congr_fun (InfinitePlace.comap_embedding_of_isReal e.toRingHom
        (w := eInf τ) (by rw [hcomap]; exact NumberField.IsTotallyReal.isReal τ)) (e.symm x)
    exact Complex.ofReal_injective (by
      rw [realEmb, InfinitePlace.embedding_of_isReal_apply, realEmb,
        InfinitePlace.embedding_of_isReal_apply, ← hcomp, hcomap])
  refine ⟨D, ?_, ?_⟩
  · ext τ
    have hmem : eInf τ ∈ D₀.ramInfPlaces ↔ eInf τ ∈ (S_inf.map eInf.toEmbedding : Set (InfinitePlace F₀)) := by rw [hinf₀]
    simp only [QuatAlg.ramInfPlaces, QuatAlg.isSplitAtInfPlace_iff, Set.mem_ofPred_eq,
      Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at hmem ⊢
    simpa [D, hreal_eq] using hmem
  · ext v
    have hmem : eFin v ∈ D₀.ramFinPlaces ↔ eFin v ∈ (S_fin.map eFin.toEmbedding : Set (New.FinPlace F₀)) := by rw [hfin₀]
    simp only [QuatAlg.ramFinPlaces, QuatAlg.isSplitAtFinPlace_iff, Set.mem_ofPred_eq,
      Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at hmem ⊢
    let f₁ : New.LocField v →+* New.LocField (eFin v) := New.locMap e.toRingHom (eFin.left_inv v)
    let f₂ : New.LocField (eFin v) →+* New.LocField v := New.locMap e.symm.toRingHom rfl
    have hsplit_iff : (∃ x y : New.LocField v,
        algebraMap F (New.LocField v) D.a * x ^ 2 + algebraMap F (New.LocField v) D.b * y ^ 2 = 1) ↔
        (∃ x y : New.LocField (eFin v),
        algebraMap F₀ (New.LocField (eFin v)) D₀.a * x ^ 2 +
          algebraMap F₀ (New.LocField (eFin v)) D₀.b * y ^ 2 = 1) :=
      ⟨fun ⟨x, y, h⟩ ↦ ⟨f₁ x, f₁ y, by simpa [D, f₁, New.locMap_algebraMap] using congrArg f₁ h⟩,
       fun ⟨x, y, h⟩ ↦ ⟨f₂ x, f₂ y, by simpa [D, f₂, New.locMap_algebraMap] using congrArg f₂ h⟩⟩
    simpa [hsplit_iff] using hmem

private lemma card_infinitePlace_eq_finrank (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, NumberField.IsTotallyReal.finrank]

/-- Existence of the totally definite quaternion algebra `D_∞/F` split at all finite places when
`[F : ℚ]` is even. -/
theorem exists_definite_quatAlg_of_even_finrank (h : Even (Module.finrank ℚ F)) :
    ∃ D : QuatAlg F, D.IsDefiniteQuat ∧ D.ramFinPlaces = ∅ := by
  obtain ⟨D, hinf, hfin⟩ := exists_quatAlg_with_ramification (F := F) Finset.univ ∅
    (by simpa [card_infinitePlace_eq_finrank F] using h)
  exact ⟨D, fun τ ↦ by
    have : τ ∈ D.ramInfPlaces := hinf.symm ▸ Finset.mem_coe.mpr (Finset.mem_univ τ)
    exact this, by simpa using hfin⟩

private lemma isIndefiniteCurveQuat_of_ramInfPlaces_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hinf : D.ramInfPlaces = ((Finset.univ.erase τ₀ : Finset (InfinitePlace F)) : Set (InfinitePlace F))) :
    D.IsIndefiniteCurveQuat τ₀ := by
  refine ⟨?_, fun τ hne ↦ ?_⟩
  · by_contra hns
    have hmem : τ₀ ∈ ((Finset.univ.erase τ₀ : Finset (InfinitePlace F)) : Set (InfinitePlace F)) :=
      hinf ▸ hns
    simp at hmem
  · exact show τ ∈ D.ramInfPlaces from hinf.symm ▸ by simp [hne]

/-- Existence of the indefinite Shimura-curve quaternion algebra `D₁/F` split at `τ₀` and at all
finite places when `[F : ℚ]` is odd. -/
theorem exists_indefinite_quatAlg_of_odd_finrank (h : Odd (Module.finrank ℚ F))
    (τ₀ : InfinitePlace F) :
    ∃ D : QuatAlg F, D.IsIndefiniteCurveQuat τ₀ ∧ D.ramFinPlaces = ∅ := by
  have hev : Even ((Finset.univ.erase τ₀).card + (∅ : Finset (New.FinPlace F)).card) := by
    rw [Finset.card_empty, add_zero, Finset.card_erase_of_mem (Finset.mem_univ τ₀),
      Finset.card_univ, card_infinitePlace_eq_finrank F]
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by omega⟩
  obtain ⟨D, hinf, hfin⟩ := exists_quatAlg_with_ramification (F := F) (Finset.univ.erase τ₀) ∅ hev
  exact ⟨D, isIndefiniteCurveQuat_of_ramInfPlaces_eq hinf, by simpa using hfin⟩

/-- Existence of the indefinite Shimura-curve quaternion algebra `D_{v₀}/F` split at `τ₀` and
ramified at the single finite place `v₀` (and all `τ ≠ τ₀`) when `[F : ℚ]` is even. -/
theorem exists_indefinite_quatAlg_ramAt_one_finPlace (h : Even (Module.finrank ℚ F))
    (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F) :
    ∃ D : QuatAlg F, D.IsIndefiniteCurveQuat τ₀ ∧ D.ramFinPlaces = {v₀} := by
  have hev : Even ((Finset.univ.erase τ₀).card + ({v₀} : Finset (New.FinPlace F)).card) := by
    rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ τ₀),
      Finset.card_univ, card_infinitePlace_eq_finrank F, Nat.sub_add_cancel (by
        rw [← card_infinitePlace_eq_finrank F]; exact Fintype.card_pos)]
    exact h
  obtain ⟨D, hinf, hfin⟩ :=
    exists_quatAlg_with_ramification (F := F) (Finset.univ.erase τ₀) {v₀} hev
  exact ⟨D, isIndefiniteCurveQuat_of_ramInfPlaces_eq hinf, by simpa using hfin⟩

end Lib.HilbertGalois
