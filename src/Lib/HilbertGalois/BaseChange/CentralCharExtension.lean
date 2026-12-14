module

public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
import Lib.HilbertGalois.BaseChange.CentralCharWeakApprox
import Lib.HilbertGalois.BaseChange.MaximalOrderEnlargement
import Lib.HilbertGalois.Glue.EvenDegreeLimit
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Packaging `QuatOrdinaryData` from `shimizu_bergman_jl_even`

Re-exports `MaximalOrderEnlargement` and `CentralCharWeakApprox` and packages the even-degree
Shimizu–Bergman Jacquet–Langlands transfer of an `ℓ`-ordinary Hilbert cusp form `f` into
`QuatOrdinaryData ℓ F k O' ι v`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section CentralChar

variable {F : Type} [Field F] [NumberField F]

private lemma evalAt_singleQuatUnit_self (D : QuatAlg F)
    (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)

private lemma evalAt_singleQuatUnit_ne (D : QuatAlg F)
    {v w : New.FinPlace F} (hw : w ≠ v) (u : (D.atFinPlace v)ˣ) :
    D.evalAt w (D.singleQuatUnit v u) = 1 := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])

private lemma ideal_map_locInt_eq_pow {F : Type} [Field F] [NumberField F]
    {𝔫 : (Ideal (𝓞 F))⁰} {v : New.FinPlace F} (hv_dvd : v.asIdeal ∣ 𝔫.1) :
    ∃ r_v : ℕ, 0 < r_v ∧ ∀ x : New.LocInt v,
      x ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ↔
        Valued.v (algebraMap (New.LocInt v) (New.LocField v) x) ≤ WithZero.exp (-(r_v : ℤ)) := by
  classical
  have h𝔫0 : 𝔫.1 ≠ 0 := nonZeroDivisors.ne_zero 𝔫.2
  let r_v : ℕ := (Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors
  have hr_pos : 0 < r_v :=
    Nat.pos_of_ne_zero ((Associates.count_ne_zero_iff_dvd h𝔫0 v.irreducible).mpr hv_dvd)
  let 𝔪 : Ideal (𝓞 F) := ∏ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : w ≠ v), w.maxPowDividing 𝔫.1
  have hprod : ∏ᶠ w : HeightOneSpectrum (𝓞 F), w.maxPowDividing 𝔫.1 = v.asIdeal ^ r_v * 𝔪 :=
    (mul_finprod_cond_ne v (Ideal.hasFiniteMulSupport h𝔫0)).symm
  have hfac : 𝔫.1 = v.asIdeal ^ r_v * 𝔪 :=
    (Ideal.finprod_heightOneSpectrum_factorization h𝔫0).symm.trans hprod
  have hm_ndvd : ¬ v.asIdeal ∣ 𝔪 := by
    intro h
    apply Ideal.finprod_not_dvd v 𝔫.1 h𝔫0
    rw [hprod, pow_succ]
    exact mul_dvd_mul_left (v.asIdeal ^ r_v) h
  have hm_top : Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔪 = ⊤ := by
    obtain ⟨x, hx𝔪, hxv⟩ :=
      IsConcreteLE.not_le_iff_exists.mp (fun hle ↦ hm_ndvd (Ideal.dvd_iff_le.mpr hle))
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx𝔪)
      ((v.isUnit_algebraMap_adicCompletionIntegers_iff x).mpr hxv)
  have hI_eq : Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 =
      IsLocalRing.maximalIdeal (New.LocInt v) ^ r_v := by
    rw [hfac, Ideal.map_mul, Ideal.map_pow, hm_top, Ideal.mul_top,
      v.map_asIdeal_adicCompletionIntegers]
  refine ⟨r_v, hr_pos, fun x ↦ ?_⟩
  rw [hI_eq, v.mem_maximalIdeal_pow_iff]; rfl

private lemma isLocalLevelAt_of_isExactQuatLevelK1 {F : Type} [Field F] [NumberField F]
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {K : Subgroup D.QuatAdelic} (hK : IsExactQuatLevelK1 D 𝒪 𝔫 φ K)
    {v : New.FinPlace F} {r_v : ℕ}
    (hx_mem_iff : ∀ x : New.LocInt v,
      x ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ↔
        Valued.v (algebraMap (New.LocInt v) (New.LocField v) x) ≤ WithZero.exp (-(r_v : ℤ))) :
    IsLocalLevelAt D K v (φ v) (locK1 v r_v) := by
  refine ⟨fun g hg ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨M, hM, hg10⟩ := hg.1
    obtain ⟨Mi, hMi, hgi10⟩ := (inv_mem hg).1
    have hM10 : (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 0 ∈
        Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 := by
      rw [hx_mem_iff]
      have heq : algebraMap (New.LocInt v) (New.LocField v) (M.val 1 0) = g.val 1 0 := by
        rw [← hM]; rfl
      rw [heq]; exact hg10
    have hM11 : (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 1 - 1 ∈
        Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 := by
      rw [hx_mem_iff, map_sub, map_one]
      have heq : algebraMap (New.LocInt v) (New.LocField v) (M.val 1 1) = g.val 1 1 := by
        rw [← hM]; rfl
      rw [heq]; exact hg.2
    have hMi10 : (Mi : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 0 ∈
        Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 := by
      rw [hx_mem_iff]
      have heq : algebraMap (New.LocInt v) (New.LocField v) (Mi.val 1 0) = (g⁻¹).val 1 0 := by
        rw [← hMi]; rfl
      rw [heq]; exact hgi10
    let x := Units.map (φ v).symm.toMonoidHom g
    refine (hK.2.2 (D.singleQuatUnit v x)).mpr ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · by_cases hw : w = v
      · subst hw
        rw [evalAt_singleQuatUnit_self, ← map_inv, evalAt_singleQuatUnit_self]
        refine ⟨(hK.2.1 w _).mpr ⟨M.val, ?_, hM10⟩, (hK.2.1 w _).mpr ⟨Mi.val, ?_, hMi10⟩⟩
        · have hxval : φ w (x : D.atFinPlace w) = g.val := by simp [x]
          rw [hxval, ← hM]; rfl
        · have hxinv : φ w ((x⁻¹ : (D.atFinPlace w)ˣ) : D.atFinPlace w) = (g⁻¹).val := by
            simp [x, ← map_inv]
          rw [hxinv, ← hMi]; rfl
      · rw [evalAt_singleQuatUnit_ne D hw, ← map_inv, evalAt_singleQuatUnit_ne D hw]
        exact ⟨Subring.one_mem _, Subring.one_mem _⟩
    · by_cases hw : w = v
      · subst hw
        refine ⟨M, ?_, hM10, hM11⟩
        rw [hM, evalAt_singleQuatUnit_self]
        ext i j; simp [x]
      · refine ⟨1, ?_, by simp, by simp⟩
        rw [evalAt_singleQuatUnit_ne D hw, map_one, map_one]
  · obtain ⟨M, hM, hM10, hM11⟩ := ((hK.2.2 k).mp hk).2 v
    refine ⟨⟨M, hM, ?_⟩, ?_⟩
    · have heq : ((Units.map (φ v).toMonoidHom (D.evalAt v k) :
          GL (Fin 2) (New.LocField v)).val 1 0) =
          algebraMap (New.LocInt v) (New.LocField v) (M.val 1 0) := by
        rw [← hM]; rfl
      rw [heq]; exact (hx_mem_iff _).mp hM10
    · have heq : ((Units.map (φ v).toMonoidHom (D.evalAt v k) :
          GL (Fin 2) (New.LocField v)).val 1 1 - 1) =
          algebraMap (New.LocInt v) (New.LocField v) (M.val 1 1 - 1) := by
        rw [← hM, map_sub, map_one]; rfl
      rw [heq]; exact (hx_mem_iff _).mp hM11

/-- Packages the even-degree Shimizu–Bergman Jacquet–Langlands transfer of an `ℓ`-ordinary Hilbert
cusp form `f` into `QuatOrdinaryData ℓ F k O' ι v` at `v ∣ ℓ`, also exposing `locK1` level and
`U_{v₀}`-eigenvalue at a second place `v₀ ∣ ℓ`. -/
theorem quatOrdinaryData_of_cuspForm_two [NumberField.IsTotallyReal F]
    (hJL : QuaternionJLProp) {ℓ : ℕ} [Fact ℓ.Prime]
    (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (h𝔫 : ∀ u : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ u.asIdeal → u.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0)
    {a α : HeightOneSpectrum (𝓞 F) → O'}
    (ha : ∀ u : HeightOneSpectrum (𝓞 F), ¬ u.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 u) f = ι (a u) • f)
    (hα : ∀ u : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ u.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 u) f = ι (α u) • f)
    (hαu : ∀ u : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ u.asIdeal → IsUnit (α u))
    (v v₀ : New.FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal) :
    ∃ Q : QuatOrdinaryData ℓ F k O' ι v,
      Q.α_v = α v ∧
      v₀ ∈ Q.S ∧
      (∃ r_v0 : ℕ, 0 < r_v0 ∧ IsLocalLevelAt Q.D Q.K v₀ (Q.φ v₀) (locK1 v₀ r_v0)) ∧
      quatHeckeU Q.D v₀ (Q.φ v₀) Q.K Q.f_D = ι (α v₀) • Q.f_D ∧
      (∀ u : New.FinPlace F, u ∉ Q.S ↔ ¬ u.asIdeal ∣ 𝔫.1) ∧
      (∀ u : New.FinPlace F, u ∉ Q.S →
        Q.a_T u = ι (a u) ∧
        Q.a_S u = ι (charOnIdeal ψ u.asIdeal) * (u.q : ℂ) ^ (k - 2)) := by
  classical
  obtain ⟨D, 𝒪, φ, K, f_D, hD_def, -, hK_exact, hK_open, hfD_mem, hfD_ne,
    hfD_T, hfD_U, hfD_Z⟩ :=
    hJL.shimizu_bergman_jl_even ℓ F hdeg heven k hk_odd hk3 𝔫 h𝔫 O' ι hι ψ f
      hf hf0 a α ha hα hαu
  obtain ⟨𝒪_max, -, hK_le, h𝒪_max⟩ := exists_maximal_order_enlargement D 𝒪 𝔫 φ K hK_exact
  obtain ⟨ω, hω_open, hf_char, hω_prin, hω_div, hω_off⟩ :=
    centralChar_of_shimizu_bergman_jl_even (ℓ := ℓ) hk_odd hk3 hι hK_exact hfD_mem hfD_ne hfD_Z
  let S : Finset (New.FinPlace F) := (idealDivisors 𝔫).biUnion fun 𝔯 ↦
    if h : 𝔯.1.IsPrime then
      {⟨𝔯.1, h, by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔯.2⟩}
    else ∅
  have hv_S (u : New.FinPlace F) : u ∉ S ↔ ¬ u.asIdeal ∣ 𝔫.1 := not_congr ⟨fun hu ↦ by
    obtain ⟨𝔯, h𝔯, hur⟩ := Finset.mem_biUnion.mp hu
    split_ifs at hur with hp
    · rw [Finset.mem_singleton.mp hur]; exact mem_idealDivisors_iff.mp h𝔯
    · simp at hur,
    fun hu ↦ Finset.mem_biUnion.mpr ⟨primeIdeal0 u, mem_idealDivisors_iff.mpr hu, by simp [u.isPrime]⟩⟩
  have hv_dvd : v.asIdeal ∣ 𝔫.1 := h𝔫 v hv
  have hv₀_dvd : v₀.asIdeal ∣ 𝔫.1 := h𝔫 v₀ hv₀
  obtain ⟨r_v, hr_pos, hx_mem_iff⟩ := ideal_map_locInt_eq_pow hv_dvd
  obtain ⟨r_v0, hr0_pos, hx0_mem_iff⟩ := ideal_map_locInt_eq_pow hv₀_dvd
  refine ⟨{
    D := D
    D_def := hD_def
    𝒪 := 𝒪_max
    φ := φ
    localOrder_at_v := h𝒪_max v
    K := K
    K_open := hK_open
    K_le := hK_le
    S := S
    v_mem_S := by_contra fun h ↦ (hv_S v).mp h hv_dvd
    maxCompact_off := fun u hu ↦
      Glue.isMaximalCompactAt_of_isExactQuatLevelK1 hK_exact ((hv_S u).mp hu)
    r_v := r_v
    r_v_pos := hr_pos
    level_at_v := isLocalLevelAt_of_isExactQuatLevelK1 hK_exact hx_mem_iff
    ω := ω
    ω_open := hω_open
    ω_principal := hω_prin
    ω_unit_vals_O' := (hω_div v hv_dvd).1
    ω_unif_val_O' := (hω_div v hv_dvd).2
    f_D := f_D
    f_D_mem := hf_char
    f_D_ne := hfD_ne
    a_T := fun u ↦ ι (a u)
    a_S := fun u ↦ ι (charOnIdeal ψ u.asIdeal) * (u.q : ℂ) ^ (k - 2)
    heckeT_off := fun u hu ↦ hfD_T u ((hv_S u).mp hu)
    heckeS_off := fun u hu ↦ funext fun g ↦ by
      change f_D (g * D.diagAtPlace u (φ u) (New.uniformizer u) (New.uniformizer u)) =
        (ι (charOnIdeal ψ u.asIdeal) * (u.q : ℂ) ^ (k - 2)) • f_D g
      rw [(Glue.diagAtPlace_uniformizer_eq_scalarAdelic D u (φ u)).1,
        hf_char.2 (New.locIdele u (New.uniformizer u)) g, hω_off u ((hv_S u).mp hu)]
    a_S_eq_ω := fun u hu ↦ (hω_off u ((hv_S u).mp hu)).symm
    α_v := α v
    α_v_unit := hαu v hv
    heckeU_v := hfD_U v hv
  }, rfl, by_contra fun h ↦ (hv_S v₀).mp h hv₀_dvd,
    ⟨r_v0, hr0_pos, isLocalLevelAt_of_isExactQuatLevelK1 hK_exact hx0_mem_iff⟩,
    hfD_U v₀ hv₀, hv_S, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Packages the even-degree Shimizu–Bergman Jacquet–Langlands transfer of an `ℓ`-ordinary Hilbert
cusp form `f` into `QuatOrdinaryData ℓ F k O' ι v` at a chosen place `v ∣ ℓ`. -/
theorem quatOrdinaryData_of_cuspForm [NumberField.IsTotallyReal F]
    (hJL : QuaternionJLProp) {ℓ : ℕ} [Fact ℓ.Prime]
    (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (h𝔫 : ∀ u : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ u.asIdeal → u.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0)
    {a α : HeightOneSpectrum (𝓞 F) → O'}
    (ha : ∀ u : HeightOneSpectrum (𝓞 F), ¬ u.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 u) f = ι (a u) • f)
    (hα : ∀ u : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ u.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 u) f = ι (α u) • f)
    (hαu : ∀ u : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ u.asIdeal → IsUnit (α u))
    (v : New.FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) :
    ∃ Q : QuatOrdinaryData ℓ F k O' ι v,
      Q.α_v = α v ∧
      (∀ u : New.FinPlace F, u ∉ Q.S ↔ ¬ u.asIdeal ∣ 𝔫.1) ∧
      (∀ u : New.FinPlace F, u ∉ Q.S →
        Q.a_T u = ι (a u) ∧
        Q.a_S u = ι (charOnIdeal ψ u.asIdeal) * (u.q : ℂ) ^ (k - 2)) := by
  obtain ⟨Q, hα_eq, _, _, _, hnd, hmatch⟩ :=
    quatOrdinaryData_of_cuspForm_two hJL hdeg heven hk_odd hk3 h𝔫 hι hf hf0 ha hα hαu v v hv hv
  exact ⟨Q, hα_eq, hnd, hmatch⟩

end CentralChar

end Lib.HilbertGalois.BaseChange
