module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeLocalMat
public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeDecomp
public import Lib.HilbertGalois.Carayol.CarayolWoodsHoleBridgeAux1
import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeTransfer

/-!
# Discharge of `CarayolGPrimeTraceInterfaceEWP`

Closes `CarayolGPrimeTraceInterfaceEWP` (`carayolGPrimeTraceInterfaceEWP_proved`) and hence
`CarayolGPrimeTraceInterface` (`carayolGPrimeTraceInterface_proved`) from
`CarayolGPrimeHeckeTransfer.carayol_gPrime_woodsHole_elliptic_trace_unif` by:
1. Identifying `carayolSimilProIwahoriAt w₁ φ₁ K₀ = carayolProIwahoriLevel w₁ φ₁ K₀`.
2. Supplying `(c_s, e_c)` from `carayolCentralScalar` / `carayolCentralIdele` and verifying
   integrality `hc_int` and `star`-place uniformizer domination `hc_star`.
3. Reindexing the word sum kernel from `WordIdxG' (SplitGenIdxG' gen') L` to
   `CarayolIntWordIdx gen L`, preserving `gPrimeHeckeWeight` and `(E, W, P)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField UpperHalfPlane Valued
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LevelAndCentralHelpers

private lemma carayolSimilLocalMatrixAt_eq_carayolLocalMatAt {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) :
    carayolSimilLocalMatrixAt w₁ φ₁ = carayolLocalMatAt w₁ φ₁ := by
  ext1 x; apply Units.ext; rfl

lemma carayolSimilProIwahoriAt_eq_carayolProIwahoriLevel {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K₀ : Subgroup (carayolSimilAdelic D d)) :
    carayolSimilProIwahoriAt w₁ φ₁ K₀ = carayolProIwahoriLevel w₁ φ₁ K₀ := by
  simp only [carayolSimilProIwahoriAt, carayolProIwahoriLevel,
    carayolSimilLocalMatrixAt_eq_carayolLocalMatAt]

omit [IsTotallyReal F] in
private lemma carayolCentralIdele_mem_O {d p : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) (b : ℤ) (q_nat : ℕ) (hq : 0 < q_nat) :
    (carayolCentralIdele (F := F) (d := d) hp b q_nat hq).val ∈ New.Ô (cmCompositum F d) := by
  refine New.mem_Ô.mpr fun w' ↦ ?_
  rw [carayolCentralIdele_apply]
  split_ifs
  · have hcast : (q_nat : New.LocField w') =
        algebraMap (cmCompositum F d) (New.LocField w')
          ((q_nat : 𝓞 (cmCompositum F d)) : cmCompositum F d) := by
      simp
    rw [hcast, New.v_algebraMap_eq_intValuation]
    exact w'.intValuation_le_one _
  · simp

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma prime_mem_finPlace_of_q_eq_pow {v : New.FinPlace F} {p f : ℕ} (hp : p.Prime)
    (hq : v.q = p ^ f) : (p : 𝓞 F) ∈ v.asIdeal := by
  obtain ⟨q_pr, f', _, hq_mem, hq_pr, hqf⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  have hm := Nat.minFac_prime v.one_lt_q.ne'
  have hdvd1 : v.q.minFac ∣ p ^ f := by rw [← hq]; exact Nat.minFac_dvd v.q
  have hdvd2 : v.q.minFac ∣ q_pr ^ f' := by rw [← hqf]; exact Nat.minFac_dvd v.q
  have hmin : v.q.minFac = p := (Nat.prime_dvd_prime_iff_eq hm hp).mp (hm.dvd_of_dvd_pow hdvd1)
  have hpeq : p = q_pr := hmin ▸ (Nat.prime_dvd_prime_iff_eq hm hq_pr).mp (hm.dvd_of_dvd_pow hdvd2)
  exact hpeq ▸ hq_mem

omit [IsTotallyReal F] in
private lemma star_mem_carayolStarHalfPlaces {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : New.FinPlace (cmCompositum F d)}
    {p f : ℕ} (hp : p.Prime) (hq : (w.below F).q = p ^ f) {b : ℤ}
    (hmem : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) :
    star w ∈ carayolStarHalfPlaces (F := F) (d := d) p b := by
  let E := cmCompositum F d
  have hpE : (p : 𝓞 E) ∈ w.asIdeal := by
    simpa [New.FinPlace.mem_comap] using prime_mem_finPlace_of_q_eq_pow hp hq
  refine ⟨by rw [New.mem_star_place]; simpa using hpE, ?_⟩
  rw [New.mem_star_place]
  simpa [star_sub] using hmem

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma v_carayolLocCast {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) (y : New.LocField u₂) :
    Valued.v (carayolLocCast h y) = Valued.v y := by
  subst h; rfl

private lemma carayolCentralIdele_star_unif_le_one {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : New.FinPlace (cmCompositum F d)}
    {p f : ℕ} (hp : p.Prime) (hq : (w.below F).q = p ^ f) {b : ℤ}
    (hmem : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) :
    Valued.v ((carayolCentralIdele (F := F) (d := d) hp b (p ^ f) (pow_pos hp.pos f)).val (star w) *
      (carayolLocFieldIncl d (star w)
        (carayolLocCast (star_place_below_eq w) (New.uniformizer (w.below F)).1))⁻¹) ≤ 1 := by
  have hstar_mem := star_mem_carayolStarHalfPlaces hp hq hmem
  rw [carayolCentralIdele_apply]
  simp only [hstar_mem, ↓reduceIte]
  let φ := (carayolLocFieldIncl d (star w)).comp (carayolLocCast (star_place_below_eq w))
  have hcast : ((p ^ f : ℕ) : New.LocField (star w)) *
      (carayolLocFieldIncl d (star w)
        (carayolLocCast (star_place_below_eq w) (New.uniformizer (w.below F)).1))⁻¹ =
      φ (((p ^ f : ℕ) : New.LocField (w.below F)) * (New.uniformizer (w.below F)).1⁻¹) := by
    simp [φ, map_mul, map_inv₀]
  rw [hcast]
  have hloc : Valued.v (φ (((p ^ f : ℕ) : New.LocField (w.below F)) *
      (New.uniformizer (w.below F)).1⁻¹)) ≤ 1 ↔
      Valued.v (((p ^ f : ℕ) : New.LocField (w.below F)) *
        (New.uniformizer (w.below F)).1⁻¹) ≤ 1 := by
    change Valued.v (New.locMap (algebraMap F (cmCompositum F d)) rfl
      (carayolLocCast (star_place_below_eq w) _)) ≤ 1 ↔ _
    rw [New.v_locMap_le_one_iff, v_carayolLocCast]
  rw [hloc, mul_comm, New.v_uniformizer_inv_mul_le_one_iff]
  have hf_pos : 0 < f := by
    by_contra h0
    have hf0 : f = 0 := by omega
    have h1 := (w.below F).one_lt_q
    rw [hq, hf0, pow_zero] at h1
    exact lt_irrefl 1 h1
  have hq_mem : ((p ^ f : ℕ) : 𝓞 F) ∈ (w.below F).asIdeal := by
    rw [Nat.cast_pow]
    exact (w.below F).asIdeal.pow_mem_of_mem (prime_mem_finPlace_of_q_eq_pow hp hq) f hf_pos
  have hcastF : ((p ^ f : ℕ) : New.LocField (w.below F)) =
      algebraMap F (New.LocField (w.below F)) (((p ^ f : ℕ) : 𝓞 F) : F) := by simp
  rw [hcastF, New.v_algebraMap_eq_intValuation]
  exact ((w.below F).intValuation_lt_one_iff_mem _).mpr hq_mem

end LevelAndCentralHelpers

section WordReindexHelpers

private lemma carayolIntGenEig_eq {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    (w : QuatWeight F) (g : CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) :
    let c_s := carayolCentralScalar D (f := g.f) g.hp g.hdvd g.hcop
    let e_c := carayolCentralIdele (F := F) (d := d) g.hp g.b (g.p ^ g.f) (pow_pos g.hp.pos g.f)
    let tw : ℂ := ((carayolSimilScaleVal c_s : ℚ) : ℂ) ^ (-∑ τ : InfinitePlace F, w.detPow τ)
    let χ_eff : ℂ := tw * (χ₀ e_c : ℂ)
    (if g.gen.isT then χ_eff * carayolSplitHeckeEig g.gen
     else χ_eff ^ 2 * carayolSplitHeckeEig g.gen) = carayolIntGenEig w g := by
  intro c_s e_c tw χ_eff
  have htw : tw = (g.p ^ g.f : ℂ) ^ (-∑ τ : InfinitePlace F, w.detPow τ) := by
    dsimp only [tw, c_s]
    rw [carayolCentralScalar_scale]
    push_cast
    rfl
  dsimp only [χ_eff, carayolIntGenEig, carayolSplitHeckeEig]
  rw [htw]
  by_cases h : g.gen.isT = true
  · simp only [h, ↓reduceIte]; dsimp only [e_c]; ring
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; dsimp only [e_c]; ring

private def wordIdxEquiv {σ : Type} {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) :
    ∀ L : List σ, WordIdxG' (SplitGenIdxG' (fun s ↦ (gen s).gen)) L ≃ CarayolIntWordIdx gen L
  | [] => Equiv.refl Unit
  | _ :: L => Equiv.prodCongr (Equiv.refl _) (wordIdxEquiv gen L)

private lemma condCosetElem_true {C α : Type} (hT : C → α) (hF : α) {b : Bool} (hb : b = true)
    (i : if b = true then C else Unit) :
    condCosetElem hT hF b i = hT (cast (by simp [hb]) i) := by
  subst hb; rfl

private lemma condCosetElem_false {C α : Type} (hT : C → α) (hF : α) {b : Bool} (hb : b = false)
    (i : if b = true then C else Unit) :
    condCosetElem hT hF b i = hF := by
  subst hb; rfl

private lemma gPrimeSplitGenElem_eq_carayolIntGenElem {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    {σ : Type} (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) (s : σ)
    (i : SplitGenIdxG' (fun s ↦ (gen s).gen) s) :
    gPrimeSplitGenElem false (fun s ↦ (gen s).gen)
      (fun s ↦ carayolCentralScalar D (f := (gen s).f) (gen s).hp (gen s).hdvd (gen s).hcop) s i =
      carayolIntGenElem (gen s) i := by
  dsimp only [gPrimeSplitGenElem, carayolIntGenElem]
  by_cases h : (gen s).gen.isT = true
  · simp only [h, ↓reduceDIte]; rw [condCosetElem_true _ _ h i]; rfl
  · have hf : (gen s).gen.isT = false := Bool.eq_false_iff.mpr h
    simp only [h]; rw [condCosetElem_false _ _ hf i]; simp

private lemma wordSumKernelG'_eq_carayolIntWordElem {σ : Type} {D : QuatAlg F}
    {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {a_T a_S : New.FinPlace F → ℂ} (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S)
    (I : ∀ s, Finset (SplitGenIdxG' (fun s ↦ (gen s).gen) s)) :
    ∀ (L : List σ) (p : WordIdxG' (SplitGenIdxG' (fun s ↦ (gen s).gen)) L),
      (wordSumKernelG' I (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false (fun s ↦ (gen s).gen)
          (fun s ↦ carayolCentralScalar D (f := (gen s).f) (gen s).hp (gen s).hdvd (gen s).hcop))
        L).2.2 p =
        carayolIntWordElem gen L (wordIdxEquiv gen L p)
  | [], () => rfl
  | s :: L, (p₁, p₂) => by
    dsimp only [wordSumKernelG', carayolIntWordElem, wordIdxEquiv, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply]
    rw [gPrimeSplitGenElem_eq_carayolIntGenElem, wordSumKernelG'_eq_carayolIntWordElem gen I L p₂]
    rfl

private lemma gPrimeHeckeWeight_equiv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {α β : Type*} (e : α ≃ β) (I₁ : Finset α) (I₂ : Finset β) (hI : ∀ a, a ∈ I₁ ↔ e a ∈ I₂)
    (a₁ : α → ℂ) (a₂ : β → ℂ) (ha : ∀ a, a₂ (e a) = a₁ a)
    (h₁ : α → carayolSimilAdelic D d) (h₂ : β → carayolSimilAdelic D d)
    (hh : ∀ a, h₂ (e a) = h₁ a) (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K I₁ a₁ h₁ x = gPrimeHeckeWeight D K I₂ a₂ h₂ x := by
  classical
  unfold gPrimeHeckeWeight
  refine Finset.sum_bij (fun a _ ↦ e a) (fun a ha₁ ↦ (hI a).mp ha₁)
    (fun a b _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, (hI (e.symm b)).mpr (by simpa using hb), by simp⟩)
    fun a _ ↦ by simp [ha a, hh a]

end WordReindexHelpers

section Discharge

private theorem carayolGPrimeTraceInterfaceEWP_at_level
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (k : ℕ) (hw2 : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hpar : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic) (hKo : IsOpen (K : Set D.QuatAdelic))
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hφ₁ : IsMaximalCompactAt D K (w₁.below F) φ₁) (f_D : IndefQuatFn D τ₀ w)
    (hf : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf0 : f_D ≠ 0) (ω_D : (New.𝔸f F)ˣ →* ℂˣ)
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hχ_cm : ∀ τ, χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hχ_conj : ∀ τ, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (hχ_ω : ∀ a : (New.𝔸f F)ˣ, χ_base.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (hext : carayolSimilExtend f_D χ_base.val.1 ≠ 0) (isDual : Bool) (K₀ : Subgroup (carayolSimilAdelic D d))
    (hK₀o : IsOpen (K₀ : Set (carayolSimilAdelic D d))) (hK₀neat : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_iw : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)), M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    (hK₀_fac : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧ u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧ χ_base.val.1 e_u = 1 ∧
      q_u ∈ (if isDual then carayolDualLevel D K ω_D else K) ∧ Valued.v (e_u.val w₁ - 1) < 1)
    (a_T a_S : New.FinPlace F → ℂ)
    (haT : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → indefQuatHeckeT D v φ_v K f_D = a_T v • f_D)
    (haS : ∀ v φ_v, IsMaximalCompactAt D K v φ_v → ∀ z g,
      f_D z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) = a_S v • f_D z g)
    {σ : Type} (gen : σ → CarayolIntSplitGen D K (w₁.below F) d χ_base.val.1 a_T a_S)
    (hgen : ∀ s, ∀ M ∈ New.localIntGL (Fin 2) ((gen s).gen.w.below F),
      carayolSplitUnitElem (gen s).gen.w (gen s).gen.hstar (Units.map (gen s).gen.φ_v.symm.toMonoidHom M) ∈ K₀)
    (K' : Subgroup (carayolSimilAdelic D d)) (hK' : K' = carayolSimilProIwahoriAt w₁ φ₁ K₀) :
    let X := fun b : carayolCauchyIdx w τ₀ ↦ IndefGPrimeForms D τ₀ hsplit d
      (if isDual then carayolDualWeight (carayolCauchyWeight w τ₀ b.1) k else carayolCauchyWeight w τ₀ b.1)
      (if isDual then χ_base.val.1⁻¹ else χ_base.val.1) K'
    ∃ Aop : Finset (List σ) → (List σ → ℂ) → ∀ b, Module.End ℂ (X b),
      ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
        ∑ L ∈ S_words, c_w L * (L.map (carayolIntGenEig w ∘ gen)).prod = 1 →
        ¬ IsNilpotent (Aop S_words c_w ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩) ∧
        ∀ m : ℕ, 1 ≤ m →
          ∃ (ι_b : Type) (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
            (E_dat : CarayolEllipticOrbitDatumE F d w) (hD : E_dat.D_q = D) (hτ : E_dat.τ₀ = τ₀)
            (N_glob : ℕ) (C_geom : ℂ) (comp : E_dat.J → G'CurveComponents D d K')
            (orb : ∀ j : E_dat.J, G'ConjOrbit D K' (comp j).out),
            0 < N_glob ∧ C_geom ≠ 0 ∧ (hD ▸ E_dat.𝒪) = 𝒪 ∧ (∀ j, E_dat.g₀_pt j = 1) ∧
            (∀ i ∈ I_b, (h_b i).val.val ∈ adelicCarayolOrder 𝒪 d) ∧
            letI : ∀ L : List σ, Fintype (CarayolIntWordIdx gen L) := fun _ ↦ Fintype.ofFinite _
            let I_pk := I_b ×ˢ (S_words.sigma fun L ↦ (Finset.univ : Finset (CarayolIntWordIdx gen L)))
            let a_pk := fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦ a_b q.1 * c_w q.2.1
            let h_pk := fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦
              h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2
            (∀ (c : G'CurveComponents D d K') (γ : carayolSimilRatPos D d) (d₀ : D.plusGroup τ₀)
              (e_γ : (cmCompositum F d)ˣ),
              γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val →
              (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0 →
              ∀ q ∈ I_pk, c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out * h_pk q ∉ K') ∧
            (∀ j₁ ∈ E_dat.J₀, ∀ j₂ ∈ E_dat.J₀, comp j₁ = comp j₂ → HEq (orb j₁) (orb j₂) → j₁ = j₂) ∧
            (∀ (c : G'CurveComponents D d K') (o : G'ConjOrbit D K' c.out),
              (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hsplit o.out z₀ = z₀) →
              (∃ q ∈ I_pk, a_pk q ≠ 0 ∧ c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h_pk q ∈ K') →
              ∃ j ∈ E_dat.J₀, comp j = c ∧ HEq (orb j) o) ∧
            (∀ j ∈ E_dat.J₀,
              (hD ▸ ((E_dat.ε j : cmCompositum F d) • quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val)) =
                ((N_glob : cmCompositum F d) ^ 2) • (orb j).out.1⁻¹.val ∧
              E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
                  (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
                C_geom * gPrimeHeckeWeight D K' I_pk a_pk h_pk
                  ((comp j).out⁻¹ * carayolSimilRatPosToAdelic (orb j).out * (comp j).out)) ∧
            (∀ b : carayolCauchyIdx w τ₀,
              (if isDual then E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1)
               else E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1)) =
                LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m)) ∧
            HEq E_dat.e₀ (Classical.choice hindef.1) ∧
            (∀ x, ∀ u ∈ K', gPrimeHeckeWeight D K' I_pk a_pk h_pk (x * u) = gPrimeHeckeWeight D K' I_pk a_pk h_pk x) ∧
            (∀ u ∈ K', ∀ q ∈ I_pk, a_pk q ≠ 0 → ∃ q' ∈ I_pk, a_pk q' ≠ 0 ∧ (h_pk q')⁻¹ * u * h_pk q ∈ K') := by
  subst hK'
  let gen' : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ_base.val.1 a_T a_S := fun s ↦ (gen s).gen
  let c_s : σ → carayolSimilAdelic D d := fun s ↦
    carayolCentralScalar D (f := (gen s).f) (gen s).hp (gen s).hdvd (gen s).hcop
  let e_c : σ → (New.𝔸f (cmCompositum F d))ˣ := fun s ↦
    carayolCentralIdele (F := F) (d := d) (gen s).hp (gen s).b ((gen s).p ^ (gen s).f)
      (pow_pos (gen s).hp.pos (gen s).f)
  obtain ⟨Aop, hA⟩ := carayol_gPrime_woodsHole_elliptic_trace_unif D τ₀ hdeg hindef hsplit
    hw2 hw3 hpar 𝒪 hKo w₁ hw₁ φ₁ hφ₁ hf hf0 hω χ_base hχ_cm hχ_conj hχ_ω hext isDual
    hK₀o hK₀neat hK₀_iw hK₀_fac haT haS gen' hgen c_s e_c (fun _ ↦ rfl)
    (fun s ↦ carayolCentralIdele_mem_O (gen s).hp (gen s).b _ _)
    (fun s ↦ carayolCentralIdele_star_unif_le_one (gen s).hp (gen s).hq (gen s).hmem)
  refine ⟨Aop, fun S_words c_w h1 ↦ ?_⟩
  have h1' : ∑ L ∈ S_words, c_w L * (L.map fun s ↦ if (gen' s).isT
      then (((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-∑ τ : InfinitePlace F, w.detPow τ) *
        (χ_base.val.1 (e_c s) : ℂ)) * carayolSplitHeckeEig (gen' s)
      else (((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-∑ τ : InfinitePlace F, w.detPow τ) *
        (χ_base.val.1 (e_c s) : ℂ)) ^ 2 * carayolSplitHeckeEig (gen' s)).prod = 1 := by
    convert h1 using 2
    exact congrArg (c_w _ * ·) (congrArg List.prod (List.map_congr_left fun s _ ↦ carayolIntGenEig_eq w (gen s)))
  obtain ⟨hnotnil, hm⟩ := hA S_words c_w h1'
  refine ⟨hnotnil, fun m hm_pos ↦ ?_⟩
  obtain ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb,
    hN, hC, h𝒪, he₀, hg₀, hint, hW, hP, hhyp, hinj, hsurj, hpt, htr⟩ := hm m hm_pos
  refine ⟨ι_b, I_b, a_b, h_b, E_dat, hD, hτ, N_glob, C_geom, comp, orb,
    hN, hC, h𝒪, hg₀, hint, ?_⟩
  let eQ : (ι_b × Σ L : List σ, WordIdxG' (SplitGenIdxG' gen') L) ≃
      (ι_b × Σ L : List σ, CarayolIntWordIdx gen L) :=
    Equiv.prodCongr (Equiv.refl ι_b) (Equiv.sigmaCongrRight (wordIdxEquiv gen))
  let I₁ : Finset (ι_b × Σ L : List σ, WordIdxG' (SplitGenIdxG' gen') L) :=
    I_b ×ˢ (S_words.sigma fun L ↦ @Finset.univ _ (Fintype.ofFinite _))
  let a₁ := fun q : ι_b × Σ L : List σ, WordIdxG' (SplitGenIdxG' gen') L ↦ a_b q.1 * c_w q.2.1
  let I₂ : Finset (ι_b × Σ L : List σ, CarayolIntWordIdx gen L) :=
    I_b ×ˢ (S_words.sigma fun L ↦ @Finset.univ _ (Fintype.ofFinite _))
  let a₂ := fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦ a_b q.1 * c_w q.2.1
  let h₂ := fun q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L ↦
    h_b q.1 * carayolIntWordElem gen q.2.1 q.2.2
  have hI_iff : ∀ q, q ∈ I₁ ↔ eQ q ∈ I₂ := fun ⟨i, L, p⟩ ↦ by simp [I₁, I₂, eQ]
  have hI_symm : ∀ q, eQ.symm q ∈ I₁ ↔ q ∈ I₂ := fun q ↦ by rw [hI_iff, Equiv.apply_symm_apply]
  have ha_eq : ∀ q, a₂ (eQ q) = a₁ q := fun ⟨i, L, p⟩ ↦ rfl
  have ha_symm : ∀ q, a₁ (eQ.symm q) = a₂ q := fun q ↦ by rw [← ha_eq (eQ.symm q), Equiv.apply_symm_apply]
  have hh_eq (I_fin : ∀ s, Finset (SplitGenIdxG' gen' s))
      (q : ι_b × Σ L : List σ, WordIdxG' (SplitGenIdxG' gen') L) :
      h₂ (eQ q) = h_b q.1 * (wordSumKernelG' I_fin (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen' c_s) q.2.1).2.2 q.2.2 := by
    rcases q with ⟨i, L, p⟩
    exact congrArg (h_b i * ·) (wordSumKernelG'_eq_carayolIntWordElem gen I_fin L p).symm
  have hh_symm (I_fin : ∀ s, Finset (SplitGenIdxG' gen' s))
      (q : ι_b × Σ L : List σ, CarayolIntWordIdx gen L) :
      h_b (eQ.symm q).1 * (wordSumKernelG' I_fin (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen' c_s) (eQ.symm q).2.1).2.2 (eQ.symm q).2.2 = h₂ q := by
    rw [← hh_eq I_fin (eQ.symm q), Equiv.apply_symm_apply]
  have hwt_eq (I_fin : ∀ s, Finset (SplitGenIdxG' gen' s)) (x : carayolSimilAdelic D d) :
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) I₁ a₁
        (fun q ↦ h_b q.1 * (wordSumKernelG' I_fin (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem false gen' c_s) q.2.1).2.2 q.2.2) x =
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) I₂ a₂ h₂ x :=
    gPrimeHeckeWeight_equiv _ eQ I₁ I₂ hI_iff a₁ a₂ ha_eq _ h₂ (hh_eq I_fin) x
  dsimp only [I₁, a₁, I₂, a₂, h₂] at hI_iff hI_symm ha_eq ha_symm hh_eq hh_symm hwt_eq
  refine ⟨fun c γ d₀ e_γ hγ hdiscr q hq ↦ ?_, hinj, fun c o hz₀ ⟨q, hq, haq, hmem⟩ ↦ ?_,
    fun j hj ↦ ?_, htr, he₀, fun x u hu ↦ ?_, fun u hu q hq haq ↦ ?_⟩
  · have h := hhyp c γ d₀ e_γ hγ hdiscr (eQ.symm q) ((hI_symm q).mpr hq)
    dsimp only at h ⊢; rwa [hh_symm _ q] at h
  · refine hsurj c o hz₀ ⟨eQ.symm q, (hI_symm q).mpr hq, ?_, ?_⟩
    · dsimp only at haq ⊢; rwa [ha_symm q]
    · dsimp only at hmem ⊢; rwa [hh_symm _ q]
  · obtain ⟨hpt1, hpt2⟩ := hpt j hj
    exact ⟨hpt1, by rw [hpt2, hwt_eq]⟩
  · rw [← hwt_eq, ← hwt_eq]; exact hW x u hu
  · obtain ⟨q', hq', haq', hmem'⟩ := hP u hu (eQ.symm q) ((hI_symm q).mpr hq)
      (by dsimp only at haq ⊢; rwa [ha_symm q])
    refine ⟨eQ q', (hI_iff q').mp hq', ?_, ?_⟩
    · dsimp only at haq' ⊢; rwa [ha_eq q']
    · dsimp only at hmem' ⊢; rwa [← hh_eq _ q', hh_symm _ q] at hmem'

/-- **Discharged Augmented `G'` Elliptic Trace Interface (`CarayolGPrimeTraceInterfaceEWP`)**. -/
theorem carayolGPrimeTraceInterfaceEWP_proved : CarayolGPrimeTraceInterfaceEWP := by
  intro F _ _ _ _ hdeg D τ₀ hsplit hindef w k hw2 hw3 hpar 𝒪 K hKo d _ _ w₁ hw₁ φ₁ hφ₁ f_D hf
    hf0 ω_D hω χ_base hχ_cm hχ_conj hχ_ω hext isDual K₀ hK₀o hK₀neat hK₀_iw hK₀_fac a_T a_S haT
    haS σ gen hgen
  exact carayolGPrimeTraceInterfaceEWP_at_level F hdeg D τ₀ hsplit hindef w k hw2 hw3 hpar 𝒪 K hKo d
    w₁ hw₁ φ₁ hφ₁ f_D hf hf0 ω_D hω χ_base hχ_cm hχ_conj hχ_ω hext isDual K₀ hK₀o hK₀neat hK₀_iw
    hK₀_fac a_T a_S haT haS gen hgen (carayolProIwahoriLevel w₁ φ₁ K₀)
    (carayolSimilProIwahoriAt_eq_carayolProIwahoriLevel w₁ φ₁ K₀).symm

/-- **Discharged `G'` Elliptic Trace Interface (`CarayolGPrimeTraceInterface`)**. -/
theorem carayolGPrimeTraceInterface_proved : CarayolGPrimeTraceInterface :=
  carayolGPrimeTraceInterfaceEWP_proved.toCarayolGPrimeTraceInterface

end Discharge

end Lib.HilbertGalois.Carayol
