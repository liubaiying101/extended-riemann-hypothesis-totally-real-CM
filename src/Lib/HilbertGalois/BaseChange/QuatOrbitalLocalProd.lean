module

public import Lib.HilbertGalois.BaseChange.LocalTameHeckeSum
public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Mathlib.Topology.Sheaves.Presheaf

/-! # Exact restricted-product structure of `S.K'_F` and `S.K_L` -/
@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalProd

variable {F L : Type} [Field F] [NumberField F]

private lemma evalAt_singleQuatUnit_ne' (D : QuatAlg F) {u w : New.FinPlace F} (hw : w ≠ u)
    (x : (D.atFinPlace u)ˣ) : D.evalAt w (D.singleQuatUnit u x) = 1 :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele u _ : New.𝔸f F) w = 1; simp [hw])
    (by change (New.singleAdele u _ : New.𝔸f F) w = 0; simp [hw])
    (by change (New.singleAdele u _ : New.𝔸f F) w = 0; simp [hw])
    (by change (New.singleAdele u _ : New.𝔸f F) w = 0; simp [hw])

/-- Local embeddings at distinct finite places commute in `D.QuatAdelic`. -/
theorem quatLocEmb_commute_ne (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {u₁ u₂ : New.FinPlace F} (hne : u₁ ≠ u₂)
    (g₁ : GL (Fin 2) (New.LocField u₁)) (g₂ : GL (Fin 2) (New.LocField u₂)) :
    Commute (quatLocEmb D u₁ (φ u₁) g₁) (quatLocEmb D u₂ (φ u₂) g₂) := by
  have hw (w : New.FinPlace F) :
      D.evalAt w (quatLocEmb D u₁ (φ u₁) g₁ * quatLocEmb D u₂ (φ u₂) g₂) =
        D.evalAt w (quatLocEmb D u₂ (φ u₂) g₂ * quatLocEmb D u₁ (φ u₁) g₁) := by
    simp only [map_mul, quatLocEmb, MonoidHom.comp_apply]
    by_cases h1 : w = u₁
    · subst h1; rw [evalAt_singleQuatUnit_ne' D hne, mul_one, one_mul]
    · rw [evalAt_singleQuatUnit_ne' D h1, one_mul, mul_one]
  refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;> (ext1 w; first
    | exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (hw w)
    | exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (hw w)
    | exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (hw w)
    | exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (hw w))

/-- Finite-support product of local elements `quatLocEmb D u (φ u) (g u)` over `u ∈ s`. -/
def quatFinProd (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (s : Finset (New.FinPlace F))
    (g : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) : D.QuatAdelic :=
  s.noncommProd (fun u ↦ quatLocEmb D u (φ u) (g u))
    (fun _ _ _ _ hne ↦ quatLocEmb_commute_ne D φ hne _ _)

/-- Local component of `quatFinProd` at a finite place `u`. -/
theorem evalAt_quatFinProd (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (s : Finset (New.FinPlace F))
    (g : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) (u : New.FinPlace F) :
    Units.map (φ u).toMonoidHom (D.evalAt u (quatFinProd D φ s g)) =
      open scoped Classical in if u ∈ s then g u else 1 := by
  classical
  let proj : D.QuatAdelic →* GL (Fin 2) (New.LocField u) :=
    (Units.map (φ u).toMonoidHom).comp (D.evalAt u)
  have hmap := Finset.map_noncommProd s (fun w ↦ quatLocEmb D w (φ w) (g w))
    (fun x _ y _ hne ↦ quatLocEmb_commute_ne D φ hne (g x) (g y)) proj
  have h_off : ∀ w, w ≠ u → proj (quatLocEmb D w (φ w) (g w)) = 1 := fun w hw ↦ by
    simp only [proj, MonoidHom.comp_apply, quatLocEmb]
    rw [evalAt_singleQuatUnit_ne' D hw.symm, map_one]
  refine hmap.trans ?_
  split_ifs with hu
  · have hsplit := Finset.mul_noncommProd_erase s hu
      (fun w ↦ proj (quatLocEmb D w (φ w) (g w)))
      (fun x _ y _ hne ↦ (quatLocEmb_commute_ne D φ hne (g x) (g y)).map proj)
    have h1 : proj (quatLocEmb D u (φ u) (g u)) = g u := evalAt_quatLocEmb (D := D) (g u)
    have h2 : (s.erase u).noncommProd (fun w ↦ proj (quatLocEmb D w (φ w) (g w)))
        (fun x _ y _ hne ↦ (quatLocEmb_commute_ne D φ hne (g x) (g y)).map proj) = 1 :=
      (Finset.noncommProd_eq_pow_card (s.erase u) _ _ 1 fun w hw ↦
        h_off w (Finset.ne_of_mem_erase hw)).trans (one_pow _)
    exact hsplit.symm.trans (by rw [h1, h2, mul_one])
  · exact (Finset.noncommProd_eq_pow_card s _ _ 1 fun w hw ↦
      h_off w (fun h ↦ hu (h ▸ hw))).trans (one_pow _)

private lemma mem_iff_and_isLocalLevelAt_of_prod {E : Type} [Field E] [NumberField E]
    (D : QuatAlg E) (𝒪 : D.QuatOrder)
    (φ : ∀ u : New.FinPlace E,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K : Subgroup D.QuatAdelic)
    (K_loc : ∀ u : New.FinPlace E, Subgroup (GL (Fin 2) (New.LocField u)))
    (hprod : ∀ g : D.QuatAdelic, g ∈ K ↔ g ∈ D.adelicOrderUnits 𝒪 ∧
      ∀ u : New.FinPlace E, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ K_loc u)
    (hord : ∀ (u : New.FinPlace E) (g : GL (Fin 2) (New.LocField u)),
      g ∈ K_loc u → (φ u).symm g.val ∈ D.localOrder 𝒪 u) :
    (∀ g : D.QuatAdelic, g ∈ K ↔
      ∀ u : New.FinPlace E, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ K_loc u) ∧
    (∀ u : New.FinPlace E, IsLocalLevelAt D K u (φ u) (K_loc u)) := by
  have hiff : ∀ g : D.QuatAdelic, g ∈ K ↔
      ∀ u : New.FinPlace E, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ K_loc u := fun g ↦
    ⟨fun hg ↦ ((hprod g).mp hg).2, fun hg ↦ (hprod g).mpr ⟨fun u ↦
      ⟨by simpa using hord u _ (hg u), by simpa [map_inv] using hord u _ (inv_mem (hg u))⟩, hg⟩⟩
  refine ⟨hiff, fun u ↦ ⟨fun g hg ↦ (hiff _).mpr fun w ↦ ?_, fun k hk ↦ (hiff k).mp hk u⟩⟩
  by_cases hw : w = u
  · subst hw; simpa [quatLocEmb] using (evalAt_quatLocEmb (D := D) (φ_u := φ w) g).symm ▸ hg
  · rw [evalAt_singleQuatUnit_ne' D hw, map_one]; exact (K_loc w).one_mem

private lemma matInt_of_localOrder_of_maxCompact {E : Type} [Field E] [NumberField E]
    (D : QuatAlg E) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic) (u : New.FinPlace E)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) (hmax : IsMaximalCompactAt D K u φ_u)
    (hloc_int : ∀ z ∈ D.localOrder 𝒪 u,
      z.re ∈ New.LocInt u ∧ z.imI ∈ New.LocInt u ∧ z.imJ ∈ New.LocInt u ∧ z.imK ∈ New.LocInt u)
    (y : D.atFinPlace u) (hy : y ∈ D.localOrder 𝒪 u) :
    ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
      M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ_u y := by
  classical
  let f : New.LocInt u →+* New.LocField u := algebraMap (New.LocInt u) (New.LocField u)
  have hElem (e : GL (Fin 2) (New.LocInt u)) (r c : Fin 2)
      (he : (Matrix.GeneralLinearGroup.map f e : GL (Fin 2) (New.LocField u)).val =
        1 + matUnit (New.LocField u) r c) :
      φ_u.symm (matUnit (New.LocField u) r c) ∈ D.localOrder 𝒪 u := by
    have hk := (hK_le (hmax.1 e) u).1
    have hev : (D.evalAt u (D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.map f e)))).val = φ_u.symm (Matrix.GeneralLinearGroup.map f e).val := by
      simpa [quatLocEmb] using congrArg (fun m : GL (Fin 2) (New.LocField u) ↦ φ_u.symm m.val)
        (evalAt_quatLocEmb (D := D) (u := u) (φ_u := φ_u) (Matrix.GeneralLinearGroup.map f e))
    rw [hev] at hk; rw [show matUnit (New.LocField u) r c = (Matrix.GeneralLinearGroup.map f e).val - 1 by
      rw [he, add_sub_cancel_left], map_sub, map_one]; exact Subring.sub_mem _ hk (Subring.one_mem _)
  have hE01 := hElem ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩ 0 1
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit])
  have hE10 := hElem ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩ 1 0
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit])
  have hE (r c : Fin 2) : φ_u.symm (matUnit (New.LocField u) r c) ∈ D.localOrder 𝒪 u := by
    fin_cases r <;> fin_cases c
    · change φ_u.symm (matUnit (New.LocField u) 0 0) ∈ _
      rw [show matUnit (New.LocField u) 0 0 = matUnit (New.LocField u) 0 1 * matUnit (New.LocField u) 1 0 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit, Matrix.mul_apply], map_mul]
      exact Subring.mul_mem _ hE01 hE10
    · exact hE01
    · exact hE10
    · change φ_u.symm (matUnit (New.LocField u) 1 1) ∈ _
      rw [show matUnit (New.LocField u) 1 1 = matUnit (New.LocField u) 1 0 * matUnit (New.LocField u) 0 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matUnit, Matrix.mul_apply], map_mul]
      exact Subring.mul_mem _ hE10 hE01
  let basis : Fin 4 → D.atFinPlace u := ![1, quatUnitI, quatUnitJ, quatUnitK]
  let M₀ : WithZero (Multiplicative ℤ) := (1 : WithZero (Multiplicative ℤ)) ⊔
    Finset.univ.sup fun p : Fin 4 × Fin 2 × Fin 2 ↦ Valued.v ((φ_u (basis p.1)) p.2.1 p.2.2)
  have h_bound (z) (hz : z ∈ D.localOrder 𝒪 u) (i j : Fin 2) : Valued.v ((φ_u z) i j) ≤ M₀ := by
    obtain ⟨hre, hI, hJ, hK⟩ := hloc_int z hz
    let coord : Fin 4 → New.LocField u := ![z.re, z.imI, z.imJ, z.imK]
    rw [show z = ∑ a : Fin 4, coord a • basis a by
      rw [Fin.sum_univ_four]; ext <;> simp [coord, basis, quatUnitI, quatUnitJ, quatUnitK], map_sum, Matrix.sum_apply]
    refine Finset.sum_induction _ (fun t ↦ Valued.v t ≤ M₀)
      (fun a b ha hb ↦ (Valuation.map_add _ a b).trans (max_le ha hb)) (by simp) fun a _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, Valuation.map_mul]
    have ha_le : Valued.v (coord a) ≤ 1 := by fin_cases a <;> exact New.mem_LocInt.mp (by assumption)
    exact (mul_le_of_le_one_left' ha_le).trans (le_sup_of_le_right (Finset.le_sup
      (f := fun p : Fin 4 × Fin 2 × Fin 2 ↦ Valued.v ((φ_u (basis p.1)) p.2.1 p.2.2)) (Finset.mem_univ (a, i, j))))
  have hentry_le (i j : Fin 2) : Valued.v ((φ_u y) i j) ≤ 1 := by
    by_contra! hlt
    let p := φ_u.symm (matUnit (New.LocField u) 0 i) * y * φ_u.symm (matUnit (New.LocField u) j 0)
    have hφp : φ_u p = (φ_u y i j) • matUnit (New.LocField u) 0 0 := by
      simp only [p, map_mul, φ_u.apply_symm_apply]; ext r c; fin_cases r <;> fin_cases c <;> simp [matUnit, Matrix.mul_apply]
    have hφpn (n : ℕ) : φ_u (p ^ (n + 1)) = ((φ_u y i j) ^ (n + 1)) • matUnit (New.LocField u) 0 0 := by
      rw [map_pow, hφp]; induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ, smul_mul_smul_comm]; congr 1
                     ext r c; fin_cases r <;> fin_cases c <;> simp [matUnit, Matrix.mul_apply]
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt (zero_lt_one.trans hlt))
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt (zero_lt_one.trans_le (le_sup_left : (1 : WithZero (Multiplicative ℤ)) ≤ M₀)))
    have hk_pos : (0 : ℤ) < Multiplicative.toAdd k := by rw [← WithZero.coe_one, ← hk] at hlt; exact WithZero.coe_lt_coe.mp hlt
    let n : ℕ := Int.toNat (Multiplicative.toAdd m)
    have hn_le : Valued.v ((φ_u y i j) ^ (n + 1)) ≤ M₀ := by
      have h00 : (φ_u (p ^ (n + 1))) 0 0 = (φ_u y i j) ^ (n + 1) := by rw [hφpn n]; simp [matUnit]
      exact h00 ▸ h_bound (p ^ (n + 1)) (Subring.pow_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (hE 0 i) hy) (hE j 0)) (n + 1)) 0 0
    have hm_eq : M₀ = ↑m := hm.symm
    rw [map_pow, ← hk, hm_eq, ← WithZero.coe_pow, WithZero.coe_le_coe] at hn_le
    have h_int : ((n : ℤ) + 1) * Multiplicative.toAdd k ≤ Multiplicative.toAdd m := by
      simpa [toAdd_pow, smul_eq_mul] using show Multiplicative.toAdd (k ^ (n + 1)) ≤ Multiplicative.toAdd m from hn_le
    have hm_le : Multiplicative.toAdd m ≤ (n : ℤ) := Int.self_le_toNat _
    have h1 : ((n : ℤ) + 1) * 1 ≤ ((n : ℤ) + 1) * Multiplicative.toAdd k := Int.mul_le_mul_of_nonneg_left hk_pos (by omega)
    omega
  exact ⟨fun r c ↦ ⟨(φ_u y) r c, New.mem_LocInt.mpr (hentry_le r c)⟩, by ext r c; rfl⟩

private lemma localOrder_cofin_facts {E : Type} [Field E] [NumberField E]
    (D : QuatAlg E) (𝒪 : D.QuatOrder) :
    (∀ᶠ u in Filter.cofinite, ∀ z : D.atFinPlace u,
      z.re ∈ New.LocInt u → z.imI ∈ New.LocInt u → z.imJ ∈ New.LocInt u → z.imK ∈ New.LocInt u →
      z ∈ D.localOrder 𝒪 u) ∧
    (∀ᶠ u in Filter.cofinite, ∀ y : D.atFinPlace u, y ∈ D.localOrder 𝒪 u →
      y.re ∈ New.LocInt u ∧ y.imI ∈ New.LocInt u ∧ y.imJ ∈ New.LocInt u ∧ y.imK ∈ New.LocInt u) := by
  classical
  refine ⟨?_, ?_⟩
  · have hmem (b : D.Carrier) : ∃ s : Finset D.Carrier, (∀ y ∈ s, y ∈ 𝒪.carrier) ∧ ∃ c : D.Carrier → E, ∑ y ∈ s, c y • y = b := by
      obtain ⟨s, hs_sub, hs_span⟩ := Submodule.mem_span_finite_of_mem_span (𝒪.span_eq_top ▸ Submodule.mem_top : b ∈ Submodule.span E (𝒪.carrier : Set D.Carrier))
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hs_span; exact ⟨s, hs_sub, c, hc⟩
    let basis : Fin 4 → D.Carrier := ![1, quatUnitI, quatUnitJ, quatUnitK]
    choose s hs_sub c hc using fun i ↦ hmem (basis i)
    obtain ⟨N, hN, hN_mem⟩ := New.exists_forall_mul_mem_Ô (fun p : (Σ i : Fin 4, s i) ↦ algebraMap E (New.𝔸f E) (c p.1 p.2))
    have hmul_mem (i : Fin 4) : (N : E) • basis i ∈ 𝒪.carrier := by
      rw [← hc i, Finset.smul_sum]; refine 𝒪.carrier.sum_mem fun y hy ↦ ?_
      let r : 𝓞 E := ⟨(N : E) * c i y, New.algebraMap_mem_Ô.mp (by rw [map_mul, map_natCast]; exact hN_mem ⟨i, ⟨y, hy⟩⟩)⟩
      rw [smul_smul, show ((N : E) * c i y) • y = algebraMap E D.Carrier (r : E) * y from by rw [← Algebra.smul_def]; rfl]
      exact 𝒪.carrier.mul_mem (𝒪.int_mem r) (hs_sub i y hy)
    let c : (New.𝔸f E)ˣ := (New.isUnit_natCast_finAdele hN).unit
    let cInv : New.𝔸f E := (c⁻¹ : (New.𝔸f E)ˣ)
    refine cInv.2.mono fun u hu z hre hI hJ hK ↦ ?_
    have hmul_inv : cInv u * (N : New.LocField u) = 1 := by
      have h1 := congrArg (fun a : New.𝔸f E ↦ a u) c.inv_mul
      have hspec : (c : New.𝔸f E) = (N : New.𝔸f E) := by simp [c]
      change cInv u * (c : New.𝔸f E) u = 1 at h1; rwa [hspec] at h1
    have hterm (t : New.LocField u) (ht : t ∈ New.LocInt u) (i : Fin 4) :
        t • quatMap (algebraMap E (New.LocField u)) (basis i) ∈ D.localOrder 𝒪 u := by
      rw [show t • quatMap (algebraMap E (New.LocField u)) (basis i) =
          algebraMap (New.LocField u) (D.atFinPlace u) (t * cInv u) * quatMap (algebraMap E (New.LocField u)) ((N : E) • basis i) by
        ext <;> simp [quatMap, Algebra.algebraMap_eq_smul_one] <;>
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, show (↑N * algebraMap E (New.LocField u) _) * (t * cInv u) = t * (cInv u * (N : New.LocField u)) * algebraMap E (New.LocField u) _ by ring, hmul_inv, mul_one, mul_comm]]
      exact (D.localOrder 𝒪 u).mul_mem (Subring.subset_closure (Or.inl ⟨⟨t * cInv u, Subring.mul_mem _ ht hu⟩, rfl⟩))
        (Subring.subset_closure (Or.inr ⟨(N : E) • basis i, hmul_mem i, rfl⟩))
    rw [show z = z.re • quatMap (algebraMap E (New.LocField u)) (basis 0) + z.imI • quatMap _ (basis 1) +
        z.imJ • quatMap _ (basis 2) + z.imK • quatMap _ (basis 3) from by ext <;> simp [basis, quatMap, quatUnitI, quatUnitJ, quatUnitK]]
    exact (D.localOrder 𝒪 u).add_mem ((D.localOrder 𝒪 u).add_mem ((D.localOrder 𝒪 u).add_mem (hterm z.re hre 0) (hterm z.imI hI 1)) (hterm z.imJ hJ 2)) (hterm z.imK hK 3)
  · obtain ⟨s, _, hs_fg⟩ := 𝒪.exists_fg
    have hs_coord : ∀ᶠ u in Filter.cofinite, ∀ y : s, algebraMap E (New.LocField u) y.1.re ∈ New.LocInt u ∧
        algebraMap E (New.LocField u) y.1.imI ∈ New.LocInt u ∧ algebraMap E (New.LocField u) y.1.imJ ∈ New.LocInt u ∧ algebraMap E (New.LocField u) y.1.imK ∈ New.LocInt u :=
      Filter.eventually_all.mpr fun y ↦ (algebraMap E (New.𝔸f E) y.1.re).2.and ((algebraMap E (New.𝔸f E) y.1.imI).2.and ((algebraMap E (New.𝔸f E) y.1.imJ).2.and (algebraMap E (New.𝔸f E) y.1.imK).2))
    refine ((algebraMap E (New.𝔸f E) D.a).2.and ((algebraMap E (New.𝔸f E) D.b).2.and hs_coord)).mono fun u ⟨hau, hbu, hyc⟩ ↦ ?_
    let S_u : Subring (D.atFinPlace u) :=
      { carrier := {z | z.re ∈ New.LocInt u ∧ z.imI ∈ New.LocInt u ∧ z.imJ ∈ New.LocInt u ∧ z.imK ∈ New.LocInt u}
        one_mem' := ⟨one_mem _, zero_mem _, zero_mem _, zero_mem _⟩
        zero_mem' := ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩
        add_mem' := fun hx hy ↦ ⟨add_mem hx.1 hy.1, add_mem hx.2.1 hy.2.1, add_mem hx.2.2.1 hy.2.2.1, add_mem hx.2.2.2 hy.2.2.2⟩
        neg_mem' := fun hx ↦ ⟨neg_mem hx.1, neg_mem hx.2.1, neg_mem hx.2.2.1, neg_mem hx.2.2.2⟩
        mul_mem' := fun hx hy ↦ ⟨by
            simp only [QuaternionAlgebra.re_mul, zero_mul, add_zero]
            exact sub_mem (add_mem (add_mem (mul_mem hx.1 hy.1) (mul_mem (mul_mem hau hx.2.1) hy.2.1)) (mul_mem (mul_mem hbu hx.2.2.1) hy.2.2.1)) (mul_mem (mul_mem (mul_mem hau hbu) hx.2.2.2) hy.2.2.2),
          by simp only [QuaternionAlgebra.imI_mul, zero_mul, add_zero]
             exact add_mem (sub_mem (add_mem (mul_mem hx.1 hy.2.1) (mul_mem hx.2.1 hy.1)) (mul_mem (mul_mem hbu hx.2.2.1) hy.2.2.2)) (mul_mem (mul_mem hbu hx.2.2.2) hy.2.2.1),
          by simp only [QuaternionAlgebra.imJ_mul, zero_mul, add_zero]
             exact sub_mem (add_mem (add_mem (mul_mem hx.1 hy.2.2.1) (mul_mem (mul_mem hau hx.2.1) hy.2.2.2)) (mul_mem hx.2.2.1 hy.1)) (mul_mem (mul_mem hau hx.2.2.2) hy.2.1),
          by simp only [QuaternionAlgebra.imK_mul, zero_mul, add_zero]
             exact add_mem (sub_mem (add_mem (mul_mem hx.1 hy.2.2.2) (mul_mem hx.2.1 hy.2.2.1)) (mul_mem hx.2.2.1 hy.2.1)) (mul_mem hx.2.2.2 hy.1)⟩ }
    have hle : D.localOrder 𝒪 u ≤ S_u := Subring.closure_le.mpr <| Set.union_subset
      (by rintro _ ⟨r, rfl⟩; exact ⟨r.prop, zero_mem _, zero_mem _, zero_mem _⟩)
      (by rintro _ ⟨x, hx, rfl⟩; obtain ⟨c, rfl⟩ := hs_fg x hx; rw [map_sum]
          refine S_u.sum_mem fun y _ ↦ ?_
          have hc : algebraMap E (New.LocField u) (c y : E) ∈ New.LocInt u := New.mem_LocInt.mpr (by
            rw [← IsScalarTower.algebraMap_apply (𝓞 E) E (New.LocField u), IsScalarTower.algebraMap_apply (𝓞 E) E (New.LocField u), New.v_algebraMap_eq_intValuation]
            exact u.intValuation_le_one _)
          rw [show quatMap (algebraMap E (New.LocField u)) ((c y : E) • y.1) =
              algebraMap (New.LocField u) (D.atFinPlace u) (algebraMap E (New.LocField u) (c y : E)) * quatMap _ y.1 from by ext <;> simp [quatMap, Algebra.smul_def]]
          exact S_u.mul_mem ⟨hc, zero_mem _, zero_mem _, zero_mem _⟩ (hyc y))
    exact fun y hy ↦ hle hy

private lemma restricted_prod_of_order {E : Type} [Field E] [NumberField E]
    (D : QuatAlg E) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (φ : ∀ u : New.FinPlace E,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_loc : ∀ u : New.FinPlace E, Subgroup (GL (Fin 2) (New.LocField u)))
    (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (h_off_eq : ∀ᶠ u in Filter.cofinite, K_loc u = locMaxCompact u)
    (h_off_max : ∀ᶠ u in Filter.cofinite, IsMaximalCompactAt D K u (φ u))
    (hord : ∀ (u : New.FinPlace E) (g : GL (Fin 2) (New.LocField u)),
      g ∈ K_loc u → (φ u).symm g.val ∈ D.localOrder 𝒪 u) :
    (∀ g : D.QuatAdelic,
      {u : New.FinPlace E | Units.map (φ u).toMonoidHom (D.evalAt u g) ∉ K_loc u}.Finite) ∧
    (∀ g_loc : ∀ u : New.FinPlace E, GL (Fin 2) (New.LocField u),
      {u : New.FinPlace E | g_loc u ∉ K_loc u}.Finite →
      ∃ g : D.QuatAdelic, ∀ u : New.FinPlace E,
        Units.map (φ u).toMonoidHom (D.evalAt u g) = g_loc u) := by
  obtain ⟨hcof_in, hcof_out⟩ := localOrder_cofin_facts D 𝒪
  refine ⟨fun g ↦ ?_, fun g_loc hfin ↦ ?_⟩
  · have hcoord := g.val.re.2.and (g.val.imI.2.and (g.val.imJ.2.and (g.val.imK.2.and
      ((g⁻¹).val.re.2.and ((g⁻¹).val.imI.2.and ((g⁻¹).val.imJ.2.and (g⁻¹).val.imK.2))))))
    rw [← Filter.eventually_cofinite]
    refine (h_off_eq.and (h_off_max.and (hcof_in.and (hcof_out.and hcoord)))).mono fun u hu ↦ ?_
    rcases hu with ⟨hK_eq, hmax, hin, hout, h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [hK_eq]
    obtain ⟨M₁, hM₁⟩ := matInt_of_localOrder_of_maxCompact D 𝒪 K u (φ u) hK_le hmax hout
      (D.evalAt u g).val (hin (D.evalAt u g).val h1 h2 h3 h4)
    obtain ⟨M₂, hM₂⟩ := matInt_of_localOrder_of_maxCompact D 𝒪 K u (φ u) hK_le hmax hout
      (D.evalAt u g⁻¹).val (hin (D.evalAt u g⁻¹).val h5 h6 h7 h8)
    have hmul_id {A B : Matrix (Fin 2) (Fin 2) (New.LocInt u)} {x y : (D.atFinPlace u)ˣ}
        (hA : A.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u x)
        (hB : B.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u y) (hxy : x * y = 1) : A * B = 1 :=
      Matrix.ext fun i j ↦ Subtype.val_injective (by
        have h : (A * B).map (algebraMap (New.LocInt u) (New.LocField u)) = 1 := by
          rw [Matrix.map_mul, hA, hB, ← map_mul, ← Units.val_mul, hxy, Units.val_one, map_one]
        have hij : (((A * B) i j : New.LocInt u) : New.LocField u) =
          (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j := congrFun (congrFun h i) j
        rw [hij]; by_cases h_eq : i = j <;> simp [Matrix.one_apply, h_eq])
    let M : GL (Fin 2) (New.LocInt u) :=
      ⟨M₁, M₂, hmul_id hM₁ hM₂ (by rw [← map_mul, mul_inv_cancel, map_one]),
        hmul_id hM₂ hM₁ (by rw [← map_mul, inv_mul_cancel, map_one])⟩
    exact ⟨M, Units.ext (by change M₁.map (algebraMap (New.LocInt u) (New.LocField u)) = _; exact hM₁)⟩
  · let mkAd (f_loc : ∀ u : New.FinPlace E, GL (Fin 2) (New.LocField u))
        (hf : ∀ᶠ u in Filter.cofinite, f_loc u ∈ K_loc u) : D.AdelicRing :=
      let hmem := (hf.and hcof_out).mono fun u ⟨h, hout⟩ ↦ hout _ (hord u _ h)
      ⟨⟨fun u ↦ ((φ u).symm (f_loc u).val).re, hmem.mono fun _ h ↦ h.1⟩,
       ⟨fun u ↦ ((φ u).symm (f_loc u).val).imI, hmem.mono fun _ h ↦ h.2.1⟩,
       ⟨fun u ↦ ((φ u).symm (f_loc u).val).imJ, hmem.mono fun _ h ↦ h.2.2.1⟩,
       ⟨fun u ↦ ((φ u).symm (f_loc u).val).imK, hmem.mono fun _ h ↦ h.2.2.2⟩⟩
    have hg_cof : ∀ᶠ u in Filter.cofinite, g_loc u ∈ K_loc u := Filter.eventually_cofinite.mpr hfin
    let x := mkAd g_loc hg_cof; let y := mkAd (fun u ↦ (g_loc u)⁻¹) (hg_cof.mono fun _ h ↦ inv_mem h)
    let ev (a : D.AdelicRing) (u : New.FinPlace E) : D.atFinPlace u := ⟨a.re u, a.imI u, a.imJ u, a.imK u⟩
    have hx_eq (u : New.FinPlace E) : ev x u = (φ u).symm (g_loc u).val := QuaternionAlgebra.ext rfl rfl rfl rfl
    have hy_eq (u : New.FinPlace E) : ev y u = (φ u).symm ((g_loc u)⁻¹).val := QuaternionAlgebra.ext rfl rfl rfl rfl
    have hmul_one (a b : D.AdelicRing) (hw : ∀ u : New.FinPlace E, ev a u * ev b u = 1) : a * b = 1 :=
      QuaternionAlgebra.ext (Subtype.ext (funext fun u ↦ congrArg QuaternionAlgebra.re (hw u)))
        (Subtype.ext (funext fun u ↦ congrArg QuaternionAlgebra.imI (hw u)))
        (Subtype.ext (funext fun u ↦ congrArg QuaternionAlgebra.imJ (hw u))) (Subtype.ext (funext fun u ↦ congrArg QuaternionAlgebra.imK (hw u)))
    refine ⟨⟨x, y, hmul_one x y fun u ↦ ?_, hmul_one y x fun u ↦ ?_⟩, fun u ↦ Units.ext ?_⟩
    · rw [hx_eq u, hy_eq u, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    · rw [hx_eq u, hy_eq u, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    · show φ u (ev x u) = (g_loc u).val; rw [hx_eq u, (φ u).apply_symm_apply]

variable [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
  {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)

/-- Exact componentwise membership and local level property of `S.K'_F`. -/
theorem mem_K'_F_iff_and_isLocalLevelAt :
    (∀ g : Q.D.QuatAdelic, g ∈ S.K'_F ↔
      ∀ u : New.FinPlace F, Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g) ∈ S.K'_F_loc u) ∧
    (∀ u : New.FinPlace F, IsLocalLevelAt Q.D S.K'_F u (Q.φ u) (S.K'_F_loc u)) :=
  mem_iff_and_isLocalLevelAt_of_prod Q.D Q.𝒪 Q.φ S.K'_F S.K'_F_loc S.K'_F_prod S.K'_F_loc_order

/-- Exact componentwise membership and local level property of `S.K_L`. -/
theorem mem_K_L_iff_and_isLocalLevelAt :
    (∀ g : (baseChangeQuat Q.D L).QuatAdelic, g ∈ S.K_L ↔
      ∀ w : New.FinPlace L,
        Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F)
          (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w g) ∈ S.K_L_loc w) ∧
    (∀ w : New.FinPlace L, IsLocalLevelAt (baseChangeQuat Q.D L) S.K_L w
      (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F)))
      (S.K_L_loc w)) :=
  mem_iff_and_isLocalLevelAt_of_prod (baseChangeQuat Q.D L) S.𝒪_L
    (fun w ↦ baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F)))
    S.K_L S.K_L_loc S.K_L_prod S.K_L_loc_order

/-- Restricted-product surjectivity and a.e. integrality on `F` w.r.t. `S.K'_F_loc`. -/
theorem restricted_prod_K'_F :
    (∀ g : Q.D.QuatAdelic,
      {u : New.FinPlace F |
        Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g) ∉ S.K'_F_loc u}.Finite) ∧
    (∀ g_loc : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u),
      {u : New.FinPlace F | g_loc u ∉ S.K'_F_loc u}.Finite →
      ∃ g : Q.D.QuatAdelic, ∀ u : New.FinPlace F,
        Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g) = g_loc u) := by
  have h1 : ∀ᶠ u in Filter.cofinite, u ∉ Q.S := Filter.eventually_cofinite.mpr (by simp)
  have h2 : ∀ᶠ u in Filter.cofinite, u ∉ S.Ram_aux :=
    Filter.eventually_cofinite.mpr (S.Ram_aux.finite_toSet.subset fun _ h ↦ not_not.mp h)
  exact restricted_prod_of_order Q.D Q.𝒪 Q.K Q.φ S.K'_F_loc Q.K_le
    ((h1.and h2).mono fun u hu ↦ (S.unram_off_SL u hu.1 hu.2).1)
    (h1.mono fun u hu ↦ Q.maxCompact_off u hu) S.K'_F_loc_order

/-- Restricted-product surjectivity and a.e. integrality for `D_L.QuatAdelic` w.r.t. `S.K_L_loc`. -/
theorem restricted_prod_K_L :
    (∀ g : (baseChangeQuat Q.D L).QuatAdelic,
      {w : New.FinPlace L | Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F)
        (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w g) ∉ S.K_L_loc w}.Finite) ∧
    (∀ g_loc : ∀ w : New.FinPlace L, GL (Fin 2) (New.LocField w),
      {w : New.FinPlace L | g_loc w ∉ S.K_L_loc w}.Finite →
      ∃ g : (baseChangeQuat Q.D L).QuatAdelic, ∀ w : New.FinPlace L,
        Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F)
          (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w g) = g_loc w) := by
  have hw_cof : ∀ᶠ w in Filter.cofinite, w ∉ S.S_L := Filter.eventually_cofinite.mpr (by simp)
  exact restricted_prod_of_order (baseChangeQuat Q.D L) S.𝒪_L S.K_L
    (fun w ↦ baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F)))
    S.K_L_loc S.K_L_le
    (hw_cof.mono fun w hw ↦ by
      have hwS : w.below F ∉ Q.S := fun h ↦ hw (S.S_sub_SL w h)
      have hwR : w.below F ∉ S.Ram_aux := fun h ↦ by
        have hw_eq := (S.Ram_aux_props (w.below F) h).2.2.2.2.2.1 w rfl
        exact hw (hw_eq ▸ (S.Ram_aux_props (w.below F) h).2.2.2.1)
      exact ((S.unram_off_SL (w.below F) hwS hwR).2.1 w rfl).2)
    (hw_cof.mono fun w hw ↦ S.maxCompact_off_SL w hw) S.K_L_loc_order

end LocalProd
end Lib.HilbertGalois.BaseChange
