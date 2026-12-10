module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
public import Lib.Shimura.HeckeTower.HeckeData
import Lib.HilbertGalois.BaseChange.LocalTameHeckeRel
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux1

/-!
# Auxiliary `locK1` Hecke power law and distinct-place group-ring lift
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section HeckeOpsAux2

variable {F : Type} [Field F] [NumberField F]

theorem heckeOpsAux_quatHeckeU_locK1_pow {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {w : New.FinPlace F}
    {φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {r : ℕ} (hr : 0 < r) (hlev : IsLocalLevelAt D K w φ_w (locK1 w r))
    {x_L : (New.LocField w)ˣ} (hx_L : Valued.v x_L.val = WithZero.exp (-1)) {M : ℕ} (hM : 1 ≤ M)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) :
    (quatHeckeU D w φ_w K ^ M) f = quatHeckeOp (D.diagAtPlace w φ_w (x_L ^ M) 1) K f := by
  have hlt1 : WithZero.exp (-(r : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hU₂_unit : ∀ z ∈ locUnitCong w r hr, Valued.v (z : New.LocField w) = 1 := fun z hz ↦ by
    rw [show (z : New.LocField w) = 1 + (z.val - 1) by ring,
      Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hz.trans_lt hlt1), map_one]
  have hU₂_cong : ∀ z : New.LocField w, Valued.v (z - 1) ≤ WithZero.exp (-(r : ℤ)) →
      ∃ a : (New.LocField w)ˣ, a ∈ locUnitCong w r hr ∧ (a : New.LocField w) = z := fun z hz ↦ by
    have hz1 : Valued.v z = 1 := by
      rw [show z = 1 + (z - 1) by ring,
        Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hz.trans_lt hlt1), map_one]
    exact ⟨Units.mk0 z (fun h ↦ by simp [h] at hz1), hz, rfl⟩
  have hK1_eq : locK1 w r = locWildLevel w r ⊤ (locUnitCong w r hr) hU₂_unit hU₂_cong := by
    ext g
    exact ⟨fun ⟨hg0, hg11⟩ ↦ ⟨hg0, trivial, Units.mk0 (g.val 1 1) (fun h0 ↦ by
        have h1 : Valued.v (g.val 1 1) = 1 := by
          rw [show g.val 1 1 = 1 + (g.val 1 1 - 1) by ring,
            Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hg11.trans_lt hlt1), map_one]
        simp [h0] at h1), hg11, rfl⟩,
      fun ⟨hg0, _, u, hu, hu_eq⟩ ↦ ⟨hg0, hu_eq ▸ hu⟩⟩
  rw [hK1_eq] at hlev
  let : Fintype (New.ResField w) := Fintype.ofFinite _
  obtain ⟨hγ0, hunip, hconj_xL⟩ := heckeOpsAux_locWildLevel_tame_hyps hr hU₂_unit hU₂_cong hx_L
  obtain ⟨_, _, hconj_ϖ⟩ :=
    heckeOpsAux_locWildLevel_tame_hyps hr hU₂_unit hU₂_cong (New.v_uniformizer w)
  have hstep : ∀ {h : D.QuatAdelic → V}, (∀ k ∈ K, ∀ g : D.QuatAdelic, h (g * k) = h g) →
      quatHeckeU D w φ_w K h = quatHeckeOp (D.diagAtPlace w φ_w x_L 1) K h := by
    intro h hh
    change quatHeckeOp (D.diagAtPlace w φ_w (New.uniformizer w) 1) K h = _
    rw [quatHeckeOp_eq_tameExplicitU hlev hγ0 hunip (New.v_uniformizer w) hconj_ϖ hh,
      quatHeckeOp_eq_tameExplicitU hlev hγ0 hunip hx_L hconj_xL hh]
    let z : (New.LocField w)ˣ := (New.uniformizer w)⁻¹ * x_L
    have hz_val : Valued.v z.val = 1 := by
      simp [z, Valuation.map_mul, map_inv₀, New.v_uniformizer, hx_L, ← WithZero.exp_add]
    have hz_mem : TauCeti.diagGL ![z, 1] ∈ locWildLevel w r ⊤ (locUnitCong w r hr) hU₂_unit hU₂_cong := by
      rw [← hK1_eq]; exact ⟨mem_locGamma0_iff.mpr ⟨fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [hz_val.le], by simp [hz_val], by simp⟩, by simp⟩
    have hupper_eq : ∀ b : New.ResField w,
        tameUpperRep x_L b = tameUpperRep (New.uniformizer w) b * TauCeti.diagGL ![z, 1] := by
      intro b; rw [tameUpperRep, tameUpperRep, mul_assoc]; congr 1
      rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp [z]
    classical
    simp only [tameExplicitU, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ext1 g; simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, hupper_eq, map_mul,
      ← mul_assoc]
    exact (hh _ (hlev.1 _ hz_mem) _).symm
  have hpow_eq : ∀ m : ℕ,
      (quatHeckeU D w φ_w K ^ m) f = (quatHeckeOp (D.diagAtPlace w φ_w x_L 1) K ^ m) f ∧
      (∀ k ∈ K, ∀ g : D.QuatAdelic,
        (quatHeckeOp (D.diagAtPlace w φ_w x_L 1) K ^ m) f (g * k) =
          (quatHeckeOp (D.diagAtPlace w φ_w x_L 1) K ^ m) f g) := by
    intro m; induction m with
    | zero => exact ⟨rfl, hf⟩
    | succ m ih =>
      obtain ⟨ih_eq, ih_inv⟩ := ih
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih_eq]
      refine ⟨hstep ih_inv, ?_⟩
      obtain ⟨_, hcov, _⟩ := tameLevel_coset_reps hx_L hγ0 hunip hconj_xL
      rw [← quatLocEmb_diagGL x_L 1]
      exact heckeOpsAux_quatHeckeOp_right_inv_of_local_reps hlev hcov ih_inv
  exact (hpow_eq M).1.trans (heckeOpsAux_quatHeckeOp_wild_pow hr hU₂_unit hU₂_cong hlev hx_L hM hf)

private lemma quatFinProd_mul_distrib (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (s : Finset (New.FinPlace F)) (g₁ g₂ : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    quatFinProd D φ s (fun u ↦ g₁ u * g₂ u) = quatFinProd D φ s g₁ * quatFinProd D φ s g₂ := by
  classical
  refine Finset.induction_on s ?_ fun u t hu ih ↦ ?_
  · have h0 (g : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
        quatFinProd D φ ∅ g = 1 := Finset.noncommProd_empty _ _
    rw [h0, h0, h0, mul_one]
  · have h_ins (g : ∀ v : New.FinPlace F, GL (Fin 2) (New.LocField v)) :
        quatFinProd D φ (insert u t) g = quatLocEmb D u (φ u) (g u) * quatFinProd D φ t g :=
      Finset.noncommProd_insert_of_notMem t u _ _ hu
    rw [h_ins, h_ins, h_ins, map_mul, ih]
    have hc : Commute (quatLocEmb D u (φ u) (g₂ u)) (quatFinProd D φ t g₁) :=
      Finset.noncommProd_commute t _ _ _ fun v hv ↦
        quatLocEmb_commute_ne D φ (by rintro rfl; exact hu hv) _ _
    calc quatLocEmb D u (φ u) (g₁ u) * quatLocEmb D u (φ u) (g₂ u) *
          (quatFinProd D φ t g₁ * quatFinProd D φ t g₂)
        = quatLocEmb D u (φ u) (g₁ u) * (quatLocEmb D u (φ u) (g₂ u) * quatFinProd D φ t g₁) *
          quatFinProd D φ t g₂ := by group
      _ = _ := by rw [hc.eq]; group

private lemma quatFinProd_inv (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (s : Finset (New.FinPlace F)) (g : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    (quatFinProd D φ s g)⁻¹ = quatFinProd D φ s (fun u ↦ (g u)⁻¹) :=
  inv_eq_of_mul_eq_one_left (by
    rw [← quatFinProd_mul_distrib]
    dsimp only [quatFinProd]
    exact (Finset.noncommProd_eq_pow_card s _ _ (1 : D.QuatAdelic)
      fun _ _ ↦ by simp).trans (one_pow _))

private lemma quatFinProd_mem_of_forall {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {s : Finset (New.FinPlace F)} {g : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)}
    (hg : ∀ u ∈ s, quatLocEmb D u (φ u) (g u) ∈ K) : quatFinProd D φ s g ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => dsimp only [quatFinProd]; erw [Finset.noncommProd_empty]; exact K.one_mem
  | @insert u t hu ih =>
    dsimp only [quatFinProd]
    erw [Finset.noncommProd_insert_of_notMem t u _ _ hu]
    exact K.mul_mem (hg u (Finset.mem_insert_self u t))
      (ih fun v hv ↦ hg v (Finset.mem_insert_of_mem hv))

private lemma quatFinProd_commute_of_evalAt {D : QuatAlg F}
    {φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {s : Finset (New.FinPlace F)} {k : D.QuatAdelic}
    (hk : ∀ u ∈ s, D.evalAt u k = 1) (g : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    Commute k (quatFinProd D φ s g) :=
  Finset.noncommProd_commute _ _ _ _ fun v hv ↦ heckeOpsAux_eq_of_forall_evalAt D fun w ↦ by
    by_cases hw : w = v
    · subst hw; simp [hk w hv]
    · simp [quatLocEmb, heckeOpsAux_evalAt_singleQuatUnit_ne D hw]

theorem heckeOpsAux_exists_monoidAlgebra_of_distinct_hecke {D : QuatAlg F}
    {K : Subgroup D.QuatAdelic}
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)))
    (hlev : ∀ u, IsLocalLevelAt D K u (φ u) (K_loc u))
    (hopen : ∀ u, IsOpen (K_loc u : Set (GL (Fin 2) (New.LocField u))))
    (hcomp : ∀ u, IsCompact (K_loc u : Set (GL (Fin 2) (New.LocField u))))
    (l : List (New.FinPlace F)) (hl : l.Nodup)
    (g₀ : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    ∃ a : MonoidAlgebra ℂ D.QuatAdelic,
      (∀ q : D.QuatAdelic ⧸ K, New.Variety.cosetFn K a q =
        open scoped Classical in
        if q.out ∈ (K : Set D.QuatAdelic) * {quatFinProd D φ l.toFinset g₀} * (K : Set D.QuatAdelic)
        then 1 else 0) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V},
        (∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) →
        (l.map fun u ↦ quatHeckeOp (quatLocEmb D u (φ u) (g₀ u)) K).prod f =
          (New.rightRegular ℂ D.QuatAdelic V).asAlgebraHom a f := by
  classical
  let I (u : New.FinPlace F) := DecompQuotient (K_loc u) (K_loc u) (g₀ u)
  have (u : New.FinPlace F) : Finite (I u) :=
    heckeOpsAux_finite_decompQuotient_loc (hopen u) (hcomp u) (g₀ u)
  let (u : New.FinPlace F) : Fintype (I u) := Fintype.ofFinite _
  let rep (u : New.FinPlace F) (c : I u) : GL (Fin 2) (New.LocField u) := (c.out : _) * g₀ u
  let C (s : Finset (New.FinPlace F)) := ∀ u : s, I u.1
  let g_c {s : Finset (New.FinPlace F)} (c : C s) (u : New.FinPlace F) :
      GL (Fin 2) (New.LocField u) := if hu : u ∈ s then rep u (c ⟨u, hu⟩) else 1
  let x {s : Finset (New.FinPlace F)} (c : C s) : D.QuatAdelic := quatFinProd D φ s (g_c c)
  have hrep_props : ∀ u : New.FinPlace F,
      (∀ c : I u, ∃ k₁ ∈ K_loc u, ∃ k₂ ∈ K_loc u, rep u c = k₁ * g₀ u * k₂) ∧
      (∀ k ∈ K_loc u, ∃ c : I u, (rep u c)⁻¹ * (k * g₀ u) ∈ K_loc u) ∧
      (∀ c₁ c₂ : I u, (rep u c₁)⁻¹ * rep u c₂ ∈ K_loc u → c₁ = c₂) := fun u ↦
    ⟨fun c ↦ ⟨c.out, c.out.2, 1, (K_loc u).one_mem, by simp [rep]⟩,
     fun k hk ↦ ⟨QuotientGroup.mk ⟨k, hk⟩, by
       have hq := conj_mem_of_stabilizer (g₀ u) ⟨_, QuotientGroup.eq.mp
         (QuotientGroup.out_eq' (QuotientGroup.mk (s := (ConjAct.toConjAct (g₀ u) • K_loc u).subgroupOf (K_loc u)) ⟨k, hk⟩))⟩
       simpa [rep, mul_assoc] using hq⟩,
     fun c₁ c₂ h ↦ mk_out_mul_injective (K_loc u) (K_loc u) (g₀ u) (QuotientGroup.eq.mpr h)⟩
  have hprod_act : ∀ (m : List (New.FinPlace F)), m.Nodup →
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V},
      (∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) →
      ((m.map fun u ↦ quatHeckeOp (quatLocEmb D u (φ u) (g₀ u)) K).prod f =
        ∑ c : C m.toFinset, quatRightTranslate (x c) f) ∧
      (∀ k ∈ K, ∀ g : D.QuatAdelic,
        (m.map fun u ↦ quatHeckeOp (quatLocEmb D u (φ u) (g₀ u)) K).prod f (g * k) =
          (m.map fun u ↦ quatHeckeOp (quatLocEmb D u (φ u) (g₀ u)) K).prod f g) := by
    intro m hm
    induction m with
    | nil =>
      intro V _ _ f hf
      refine ⟨?_, hf⟩
      have : Subsingleton (C [].toFinset) :=
        ⟨fun a b ↦ funext fun v ↦ False.elim (by simpa using v.2)⟩
      let d₀ : C [].toFinset := fun v ↦ False.elim (by simpa using v.2)
      rw [List.map_nil, List.prod_nil, one_apply_eq_self, Fintype.sum_subsingleton _ d₀]
      have hx0 : x d₀ = 1 := Finset.noncommProd_empty _ _
      ext1 g; simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, hx0, mul_one]
    | cons u m' ih =>
      rw [List.nodup_cons] at hm
      have hu_not : u ∉ m'.toFinset := List.mem_toFinset.not.mpr hm.1
      intro V _ _ f hf
      obtain ⟨ih_sum, ih_inv⟩ := ih hm.2 hf
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      obtain ⟨hmem, hcov, hinj⟩ := hrep_props u
      refine ⟨?_, heckeOpsAux_quatHeckeOp_right_inv_of_local_reps (hlev u) hcov ih_inv⟩
      rw [quatHeckeOp_eq_sum_of_local_reps (hlev u) hmem hcov hinj ih_inv, ih_sum]
      let e : I u × C m'.toFinset ≃ C (u :: m').toFinset :=
        { toFun := fun p v ↦ if hv : v.1 = u then hv.symm ▸ p.1 else
            p.2 ⟨v.1, by simpa [hv] using v.2⟩
          invFun := fun c ↦ (c ⟨u, by simp⟩, fun v ↦ c ⟨v.1, by simp [v.2]⟩)
          left_inv := fun ⟨cu, cm⟩ ↦ Prod.ext (by simp) (funext fun v ↦ by
            have hv : v.1 ≠ u := fun h ↦ hu_not (h ▸ v.2)
            simp [hv])
          right_inv := fun c ↦ funext fun v ↦ by
            dsimp only
            by_cases hv : v.1 = u
            · simp [hv]; cases v; dsimp at hv; subst hv; rfl
            · simp [hv] }
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun cu _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun cm _ ↦ ?_
      have hx_eq : quatLocEmb D u (φ u) (rep u cu) * x cm = x (e (cu, cm)) := by
        have h_ins : (u :: m').toFinset = insert u m'.toFinset := by simp
        have h1 : (u :: m').toFinset.noncommProd
            (fun w ↦ quatLocEmb D w (φ w) (g_c (e (cu, cm)) w))
            (fun _ _ _ _ hne ↦ quatLocEmb_commute_ne D φ hne _ _) =
            quatLocEmb D u (φ u) (g_c (e (cu, cm)) u) *
              m'.toFinset.noncommProd (fun w ↦ quatLocEmb D w (φ w) (g_c (e (cu, cm)) w))
                (fun _ _ _ _ hne ↦ quatLocEmb_commute_ne D φ hne _ _) := by
          simpa only [h_ins] using Finset.noncommProd_insert_of_notMem m'.toFinset u
            (fun w ↦ quatLocEmb D w (φ w) (g_c (e (cu, cm)) w)) _ hu_not
        change quatLocEmb D u (φ u) (rep u cu) *
          m'.toFinset.noncommProd (fun w ↦ quatLocEmb D w (φ w) (g_c cm w)) _ =
          (u :: m').toFinset.noncommProd (fun w ↦ quatLocEmb D w (φ w) (g_c (e (cu, cm)) w)) _
        rw [h1]
        have hcong : quatFinProd D φ m'.toFinset (g_c cm) =
            quatFinProd D φ m'.toFinset (g_c (e (cu, cm))) :=
          Finset.noncommProd_congr rfl (fun v hv ↦ by
            have hvu : v ≠ u := fun h ↦ hu_not (h ▸ hv)
            simp [g_c, e, hv, hvu]) _
        dsimp only [quatFinProd] at hcong
        rw [hcong]; congr 1; simp [g_c, e]
      ext1 g; simp [← hx_eq, quatRightTranslate, mul_assoc]
  refine ⟨∑ c : C l.toFinset, MonoidAlgebra.single (x c) 1, fun q ↦ ?_, fun hf ↦ ?_⟩
  · have hcoset : New.Variety.cosetFn K (∑ c : C l.toFinset, MonoidAlgebra.single (x c) 1) q =
        ∑ c : C l.toFinset, if (x c : D.QuatAdelic ⧸ K) = q then (1 : ℂ) else 0 := by
      simp only [New.Variety.cosetFn, map_sum, LinearMap.sum_apply, MonoidAlgebra.coeff_sum]
      have hsum_apply : ∀ (s : Finset (C l.toFinset)) (F : C l.toFinset → D.QuatAdelic ⧸ K →₀ ℂ),
          (∑ c ∈ s, F c) q = ∑ c ∈ s, F c q := fun s F ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Representation.asAlgebraHom_single_one, Representation.coeff_ofMulAction,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      congr 1; rw [propext_iff, eq_comm, inv_smul_eq_iff]
      simp only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm]
    rw [hcoset]
    have hmem_dc : ∀ c : C l.toFinset,
        x c ∈ (K : Set D.QuatAdelic) * {quatFinProd D φ l.toFinset g₀} * (K : Set D.QuatAdelic) := by
      intro c
      let k_loc := quatFinProd D φ l.toFinset (fun u ↦ if hu : u ∈ l.toFinset then (c ⟨u, hu⟩).out else 1)
      have hk_loc : k_loc ∈ K := quatFinProd_mem_of_forall fun u hu ↦ by
        simp only [hu, ↓reduceDIte]; exact (hlev u).1 _ (c ⟨u, hu⟩).out.2
      have hprod : x c = k_loc * quatFinProd D φ l.toFinset g₀ := by
        rw [← quatFinProd_mul_distrib]
        exact Finset.noncommProd_congr rfl (fun u hu ↦ by simp [g_c, hu, rep]) _
      exact mem_doubleCoset.mpr ⟨k_loc, hk_loc, 1, K.one_mem, by simp [hprod]⟩
    have hinj_x : Function.Injective fun c : C l.toFinset ↦ (x c : D.QuatAdelic ⧸ K) := by
      intro c₁ c₂ hq
      have hmem := QuotientGroup.eq.mp hq
      ext ⟨u, hu⟩
      have hloc := (hlev u).2 _ hmem
      simp only [map_mul, map_inv, x, evalAt_quatFinProd, hu, ↓reduceIte, g_c] at hloc
      exact (hrep_props u).2.2 _ _ hloc
    split_ifs with hq
    · obtain ⟨k₁, hk₁, k₂, hk₂, hq_eq⟩ := mem_doubleCoset.mp hq
      let κ : ∀ u : l.toFinset, GL (Fin 2) (New.LocField u.1) :=
        fun u ↦ Units.map (φ u.1).toMonoidHom (D.evalAt u.1 k₁)
      let c : C l.toFinset := fun u ↦ QuotientGroup.mk ⟨κ u, (hlev u.1).2 k₁ hk₁⟩
      have hxc_eq : (x c : D.QuatAdelic ⧸ K) = q := by
        rw [← QuotientGroup.out_eq' q, hq_eq, QuotientGroup.eq]
        let k_prod := quatFinProd D φ l.toFinset (fun u ↦ if hu : u ∈ l.toFinset then κ ⟨u, hu⟩ else 1)
        have hk_prod : k_prod ∈ K := quatFinProd_mem_of_forall fun u hu ↦ by
          simp only [hu, ↓reduceDIte]; exact (hlev u).1 _ ((hlev u).2 k₁ hk₁)
        let k_off := k₁ * k_prod⁻¹
        have hk_off : k_off ∈ K := K.mul_mem hk₁ (K.inv_mem hk_prod)
        have hev_off : ∀ u ∈ l.toFinset, D.evalAt u k_off = 1 := fun u hu ↦ by
          simp only [k_off, map_mul, map_inv, mul_inv_eq_one]
          have hev_kp := evalAt_quatFinProd D φ l.toFinset
            (fun v ↦ if hv : v ∈ l.toFinset then κ ⟨v, hv⟩ else 1) u
          simp only [hu, ↓reduceIte] at hev_kp
          exact Units.map_injective (φ u).injective (hev_kp.symm)
        have hcomm := quatFinProd_commute_of_evalAt (φ := φ) hev_off (fun u ↦ (g_c c u)⁻¹)
        have h1 : k₁ * quatFinProd D φ l.toFinset g₀ =
            k_off * quatFinProd D φ l.toFinset (fun u ↦ if hu : u ∈ l.toFinset then κ ⟨u, hu⟩ * g₀ u else 1) := by
          have hmul : k_prod * quatFinProd D φ l.toFinset g₀ =
              quatFinProd D φ l.toFinset (fun u ↦ if hu : u ∈ l.toFinset then κ ⟨u, hu⟩ * g₀ u else 1) :=
            (quatFinProd_mul_distrib D φ l.toFinset _ _).symm.trans
              (Finset.noncommProd_congr rfl (fun u hu ↦ by simp [hu]) _)
          rw [← hmul, show k₁ = k_off * k_prod by simp [k_off], mul_assoc]
        rw [h1, ← mul_assoc _ (k_off * quatFinProd D φ l.toFinset _), ← mul_assoc (x c)⁻¹ k_off,
          show (x c)⁻¹ = quatFinProd D φ l.toFinset (fun u ↦ (g_c c u)⁻¹) from quatFinProd_inv D φ _ _,
          ← hcomm.eq, mul_assoc k_off, ← quatFinProd_mul_distrib, mul_assoc k_off]
        refine K.mul_mem hk_off (K.mul_mem (quatFinProd_mem_of_forall fun u hu ↦ ?_) hk₂)
        simp only [hu, ↓reduceDIte, g_c]
        have hq := conj_mem_of_stabilizer (g₀ u) ⟨_, QuotientGroup.eq.mp
          (QuotientGroup.out_eq' (c ⟨u, hu⟩))⟩
        exact (hlev u).1 _ (by simpa [rep, c, mul_assoc] using hq)
      rw [Finset.sum_eq_single c
        (fun c' _ hne ↦ by
          have hne' : (x c' : D.QuatAdelic ⧸ K) ≠ q := fun h ↦ hne (hinj_x (h.trans hxc_eq.symm))
          simp [hne'])
        (fun h ↦ absurd (Finset.mem_univ c) h)]
      simp [hxc_eq]
    · refine Finset.sum_eq_zero fun c _ ↦ ?_
      suffices (x c : D.QuatAdelic ⧸ K) ≠ q by simp [this]
      intro h
      rw [← QuotientGroup.out_eq' q] at h
      have hmem_k : (x c)⁻¹ * q.out ∈ K := QuotientGroup.eq.mp h
      obtain ⟨k₁, hk₁, k₂, hk₂, hx_eq⟩ := mem_doubleCoset.mp (hmem_dc c)
      exact hq (mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * ((x c)⁻¹ * q.out), K.mul_mem hk₂ hmem_k,
        by rw [show q.out = x c * ((x c)⁻¹ * q.out) by group, hx_eq]; group⟩)
  · rw [(hprod_act l hl hf).1, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Representation.asAlgebraHom_single_one]
    rfl

end HeckeOpsAux2

end Lib.HilbertGalois.BaseChange
