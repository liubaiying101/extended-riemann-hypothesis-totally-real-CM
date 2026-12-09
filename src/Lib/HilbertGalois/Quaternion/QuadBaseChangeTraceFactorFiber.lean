module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClasses
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedInv
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOps
public import Lib.HilbertGalois.Quaternion.QuadTwistedBergman
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalGlobal
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalVanish
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorOrbitalInv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorProj
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNorm
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFn
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.Tactic.Lemma

/-!
# Orbital lift from `Z_m` to `Z_cap` and non-norm class vanishing

* `baseOrbAt`: `GL₂(F)`-matrix form of `gl2EllOrbitalTerm`, invariant under conjugation + `Z_m`.
* `sum_gl2EllOrbitalTerm_eq_sum_cap`: reindexes `∑' c'` over `Z_m` to `∑' c''` over `Z_cap`
  with factor `(Nat.card (Z_m ⧸ Z_cap.subgroupOf Z_m))⁻¹`, and proves finite support over `Z_cap`.
* `baseOrbAt_word_eq_zero_of_not_range`: vanishing on `c''` outside `Set.range (quadNormClassMap)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section BaseOrbitalFiber

/-- Matrix-level elliptic orbital term at level `𝔪` for a test function `φ`. -/
def baseOrbAt [NumberField.IsTotallyReal F] (k : ℕ) (𝔪 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) (New.𝔸f F) → ℂ) (δ : GL (Fin 2) F) : ℂ :=
  if IsTotallyImaginaryElliptic δ then
    (∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ τ) + ellOrbital1D k (-ellAngle δ τ))) *
      ∑' q : Quotient (gl2EllDoubleCosetSetoid 𝔪 δ),
        ((gl2EllStabCard 𝔪 δ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * diagEmb δ * q.out)
  else 0

lemma isEll_and_tr_ne_zero_of_baseOrbAt_ne_zero [NumberField.IsTotallyReal F]
    {d k : ℕ} (𝔫 𝔪 : (Ideal (𝓞 F))⁰) (v₀ : New.FinPlace F) {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (htr : SupportedOnTrUnitDetPos v₀ φ) {δ : GL (Fin 2) F}
    (hδ : baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) δ ≠ 0) :
    IsTotallyImaginaryElliptic δ ∧ Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
  have htie : IsTotallyImaginaryElliptic δ := by
    by_contra hnot; exact hδ (by simp [baseOrbAt, hnot])
  refine ⟨htie, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : Quotient (gl2EllDoubleCosetSetoid 𝔪 δ),
      quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) ≠ 0 := by
    by_contra! h0; exact hδ (by simp [baseOrbAt, htie, h0])
  have _ : Fintype (QuadRamQuot F d 𝔫) := Fintype.ofFinite _
  rw [quadRamConjAvg_eq_sum] at hq
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  let g := q.out * u.out.1⁻¹
  have htr_v := (htr (g⁻¹ * diagEmb δ * g) (by convert hu using 2; dsimp [g]; group)).2
  have htr_conj :
      Matrix.trace ((g⁻¹ * diagEmb δ * g : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) =
        Matrix.trace ((diagEmb δ : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  rw [show ((g⁻¹ * diagEmb δ * g : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 0 0 v₀ +
      ((g⁻¹ * diagEmb δ * g : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 1 1 v₀ =
      (Matrix.trace ((g⁻¹ * diagEmb δ * g : GL (Fin 2) (New.𝔸f F)) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f F))) v₀ by simp [Matrix.trace_fin_two],
    htr_conj,
    show (Matrix.trace ((diagEmb δ : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F))) v₀ =
      algebraMap F (New.LocField v₀) (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F)) by
        simp only [Matrix.trace, Fin.sum_univ_two, FiniteAdeleRing.add_apply, map_add]; rfl] at htr_v
  intro h0; rw [h0, map_zero, map_zero] at htr_v; exact zero_ne_one htr_v

omit [Algebra F New.Ω] in
lemma baseOrbAt_conj_scalar_eq [NumberField.IsTotallyReal F]
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 𝔪 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (hZ_le : gl2CenterUnitsIn 𝔪 ≤ gl2CenterUnitsIn 𝔫)
    {δ₁ δ₂ h z : GL (Fin 2) F} (htr₁ : Matrix.trace (δ₁ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    (hz : z ∈ gl2CenterUnitsIn 𝔪) (hrel : h * δ₁ * h⁻¹ * z = δ₂)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (hφ_conj : ∀ k ∈ K1 𝔪, ∀ g, φ (k⁻¹ * g * k) = φ g)
    (hφ_z : ∀ g, φ (diagEmb z * g) = φ g) :
    baseOrbAt F k 𝔪 φ δ₁ = baseOrbAt F k 𝔪 φ δ₂ := by
  have hinv := isTIE_and_tr_ne_zero_of_conj_Z hz.1 hrel
  by_cases h₁ : IsTotallyImaginaryElliptic δ₁ <;> by_cases h₂ : IsTotallyImaginaryElliptic δ₂
  · simp only [baseOrbAt, h₁, h₂, ↓reduceIte]
    congr 1
    · exact arch_factor_eq_of_conj_scalar F hk_odd hk3 𝔫 hZ h₁ (hZ_le hz) hrel
    · exact (gl2EllDoubleCoset_conj_scalar_eq F 𝔪 htr₁ hz hrel hφ_conj hφ_z).symm
  · exact (h₂ (hinv.1.mp h₁)).elim
  · exact (h₁ (hinv.1.mpr h₂)).elim
  · simp only [baseOrbAt, h₁, h₂, ↓reduceIte]

omit [NumberField F] [Algebra F New.Ω] in
lemma conjClasses_map_rep_rel {Z_sub Z_sup : Subgroup (GL (Fin 2) F)} [Z_sub.Normal] [Z_sup.Normal]
    (hZ : Z_sub ≤ Z_sup) {c_sub : ConjClasses (GL (Fin 2) F ⧸ Z_sub)}
    {c_sup : ConjClasses (GL (Fin 2) F ⧸ Z_sup)}
    (hmap : ConjClasses.map (QuotientGroup.map Z_sub Z_sup (MonoidHom.id _) hZ) c_sub = c_sup) :
    ∃ (h : GL (Fin 2) F) (z : GL (Fin 2) F), z ∈ Z_sup ∧ h * c_sub.out.out * h⁻¹ * z = c_sup.out.out := by
  let π := QuotientGroup.map Z_sub Z_sup (MonoidHom.id _) hZ
  have hmk : ConjClasses.mk (π c_sub.out) = ConjClasses.mk c_sup.out := by
    rw [← ConjClasses.map_mk, ConjClasses.mk_out, hmap, ConjClasses.mk_out]
  obtain ⟨qh, hqh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective qh
  have hmk_eq : QuotientGroup.mk (s := Z_sup) (h * c_sub.out.out * h⁻¹) =
      QuotientGroup.mk (s := Z_sup) c_sup.out.out := by
    have hπ : π c_sub.out = QuotientGroup.mk (s := Z_sup) c_sub.out.out := by
      conv_lhs => rw [← QuotientGroup.out_eq' c_sub.out]
      rfl
    rw [← hh, hπ, ← QuotientGroup.out_eq' c_sup.out,
      ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at hqh
    exact hqh
  have hz_mem : (h * c_sub.out.out * h⁻¹)⁻¹ * c_sup.out.out ∈ Z_sup := QuotientGroup.eq.mp hmk_eq
  exact ⟨h, (h * c_sub.out.out * h⁻¹)⁻¹ * c_sup.out.out, hz_mem, by group⟩

lemma baseOrbAt_cap_eq_gl2EllOrbitalTerm [NumberField.IsTotallyReal F]
    {d k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {v₀ : New.FinPlace F} {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (htr : SupportedOnTrUnitDetPos v₀ φ)
    (c'' : ConjClasses (GL (Fin 2) F ⧸ (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫)))) :
    let 𝔪 := quadRamModulus F d 𝔫
    let Z_cap := quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn 𝔪
    let π_m := QuotientGroup.map Z_cap (gl2CenterUnitsIn 𝔪) (MonoidHom.id _) inf_le_right
    baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out =
      gl2EllOrbitalTerm k 𝔪 (quadRamConjAvg F d 𝔫 φ) (ConjClasses.map π_m c'') := by
  intro 𝔪 Z_cap π_m
  let c' := ConjClasses.map π_m c''
  change baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out =
    baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c'.out.out
  obtain ⟨h, z, hz, hrel⟩ := conjClasses_map_rep_rel F inf_le_right (c_sub := c'') (c_sup := c') rfl
  have hinv := isTIE_and_tr_ne_zero_of_conj_Z hz.1 hrel
  by_cases h0 : baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out = 0 ∧
      baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c'.out.out = 0
  · rw [h0.1, h0.2]
  · have htr_lhs : Matrix.trace (c''.out.out : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
      rcases not_and_or.mp h0 with h1 | h2
      · exact (isEll_and_tr_ne_zero_of_baseOrbAt_ne_zero F 𝔫 𝔪 v₀ htr h1).2
      · exact hinv.2.mpr (isEll_and_tr_ne_zero_of_baseOrbAt_ne_zero F 𝔫 𝔪 v₀ htr h2).2
    exact baseOrbAt_conj_scalar_eq F hk_odd hk3 𝔫 𝔪 hZ (gl2CenterUnitsIn_ram_le F d 𝔫) htr_lhs hz hrel
      (fun k hk g ↦ quadRamConjAvg_conj_K1 F 𝔫 hφ hk g)
      (fun g ↦ quadRamConjAvg_mul_diagEmb_eq F 𝔫 hφ hz g)

lemma finite_support_baseOrbAt_cap [NumberField.IsTotallyReal F]
    {d k : ℕ} (hd8 : d % 8 = 1) (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    {v₀ : New.FinPlace F} {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (htr : SupportedOnTrUnitDetPos v₀ φ) :
    let 𝔪 := quadRamModulus F d 𝔫
    let Z_cap := quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn 𝔪
    Set.Finite {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) |
      baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out ≠ 0} := by
  intro 𝔪 Z_cap
  let π_m := QuotientGroup.map Z_cap (gl2CenterUnitsIn 𝔪) (MonoidHom.id _) inf_le_right
  have _ := finite_Z_m_quot_cap F d 𝔫
  let supp' := finite_support_gl2EllOrbitalTerm_quadRamConjAvg F hd8 k 𝔫 hsq hφ
  have hsub : {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) |
        baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out ≠ 0} ⊆
      ⋃ c' ∈ supp'.toFinset, {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) | ConjClasses.map π_m c'' = c'} := by
    intro c'' hc''
    have hne'' : baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out ≠ 0 := hc''
    rw [baseOrbAt_cap_eq_gl2EllOrbitalTerm F hk_odd hk3 𝔫 hZ hφ htr c''] at hne''
    exact Set.mem_biUnion (supp'.mem_toFinset.mpr hne'') rfl
  refine (Finset.finite_toSet _ |>.biUnion fun c' hc' ↦ ?_).subset hsub
  have htr' := (isEll_and_tr_ne_zero_of_gl2EllOrbitalTerm_ne_zero F 𝔫 𝔪 v₀ htr
    (supp'.mem_toFinset.mp hc')).2
  obtain ⟨hfin, _⟩ := card_conjClasses_fiber_of_trace_ne_zero (Z_sub := Z_cap) inf_le_right
    (fun _ hz ↦ hz.1) c' htr'
  have _ := hfin
  exact Set.toFinite _

lemma sum_gl2EllOrbitalTerm_eq_sum_cap [NumberField.IsTotallyReal F]
    {d k : ℕ} (hd8 : d % 8 = 1) (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    {v₀ : New.FinPlace F} {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (htr : SupportedOnTrUnitDetPos v₀ φ) :
    let 𝔪 := quadRamModulus F d 𝔫
    let Z_cap := quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn 𝔪
    (∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪),
        gl2EllOrbitalTerm k 𝔪 (quadRamConjAvg F d 𝔫 φ) c') =
      (Nat.card (gl2CenterUnitsIn 𝔪 ⧸ Z_cap.subgroupOf (gl2CenterUnitsIn 𝔪)) : ℂ)⁻¹ *
        ∑' c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap),
          baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out := by
  intro 𝔪 Z_cap
  let π_m := QuotientGroup.map Z_cap (gl2CenterUnitsIn 𝔪) (MonoidHom.id _) inf_le_right
  have _ := finite_Z_m_quot_cap F d 𝔫
  let supp' := finite_support_gl2EllOrbitalTerm_quadRamConjAvg F hd8 k 𝔫 hsq hφ
  let supp'' := finite_support_baseOrbAt_cap F hd8 hk_odd hk3 𝔫 hZ hsq hφ htr
  rw [tsum_eq_sum (s := supp'.toFinset) (fun c' hc' ↦ by
      by_contra hne; exact hc' (supp'.mem_toFinset.mpr hne)),
    tsum_eq_sum (s := supp''.toFinset) (fun c'' hc'' ↦ by
      by_contra hne; exact hc'' (supp''.mem_toFinset.mpr hne))]
  have hmaps : ∀ c'' ∈ supp''.toFinset, ConjClasses.map π_m c'' ∈ supp'.toFinset := fun c'' hc'' ↦ by
    have hne : baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out ≠ 0 := supp''.mem_toFinset.mp hc''
    rw [baseOrbAt_cap_eq_gl2EllOrbitalTerm F hk_odd hk3 𝔫 hZ hφ htr c''] at hne
    exact supp'.mem_toFinset.mpr hne
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun c'' ↦ baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out)
  rw [← hfib, Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_
  have htr' := (isEll_and_tr_ne_zero_of_gl2EllOrbitalTerm_ne_zero F 𝔫 𝔪 v₀ htr
    (supp'.mem_toFinset.mp hc')).2
  obtain ⟨hfin, hcard⟩ := card_conjClasses_fiber_of_trace_ne_zero (Z_sub := Z_cap) inf_le_right
    (fun _ hz ↦ hz.1) c' htr'
  let fib := supp''.toFinset.filter fun c'' ↦ ConjClasses.map π_m c'' = c'
  have hsum_const : ∑ c'' ∈ fib, baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out =
      (fib.card : ℂ) * gl2EllOrbitalTerm k 𝔪 (quadRamConjAvg F d 𝔫 φ) c' := by
    rw [Finset.sum_congr rfl fun c'' hc'' ↦ by
        rw [baseOrbAt_cap_eq_gl2EllOrbitalTerm F hk_odd hk3 𝔫 hZ hφ htr c'',
          (Finset.mem_filter.mp hc'').2],
      Finset.sum_const, nsmul_eq_mul]
  have hcard_fib : fib.card = Nat.card (gl2CenterUnitsIn 𝔪 ⧸ Z_cap.subgroupOf (gl2CenterUnitsIn 𝔪)) := by
    let e : fib ≃ {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) // ConjClasses.map π_m c'' = c'} :=
      { toFun := fun ⟨c'', hc''⟩ ↦ ⟨c'', (Finset.mem_filter.mp hc'').2⟩
        invFun := fun ⟨c'', hc''⟩ ↦ ⟨c'', Finset.mem_filter.mpr ⟨supp''.mem_toFinset.mpr
          (show baseOrbAt F k 𝔪 (quadRamConjAvg F d 𝔫 φ) c''.out.out ≠ 0 by
            rw [baseOrbAt_cap_eq_gl2EllOrbitalTerm F hk_odd hk3 𝔫 hZ hφ htr c'', hc'']
            exact supp'.mem_toFinset.mp hc'), hc''⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, hcard]
  rw [hsum_const, hcard_fib, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

private lemma baseOrbAt_word_eq_zero_of_not_loc [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    (hnot_loc : ∃ (w : New.FinPlace (quadExtField F d))
      (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w),
      ¬ IsLocalTwistedNormAt F d w hwσ δ) :
    baseOrbAt F k (quadRamModulus F d 𝔫)
      (quadRamConjAvg F d 𝔫 (gl2Conv (quadRamBaseSubgroup F d 𝔫)
        (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L))) δ = 0 := by
  let _ := Fintype.ofFinite (NarrowRayClassGroup (quadExtLevel F d 𝔫))
  simp only [baseOrbAt, hδ, ↓reduceIte]
  rw [tsum_gl2EllDoubleCoset_quadRamConjAvg_finset_sum F Finset.univ hd8 𝔫 hsq _ _
      (fun c₀ g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L)
        (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L))
        (scalarGL (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))⁻¹ * g))
      (fun c₀ _ ↦ isGL2TestFn_shift_scalar (isGL2TestFn_pureTensorGL2
        (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) _
        fun v _ ↦ isLocalTestFn_qbcDownLocFactor F hd.pos hd8 h2 hσ 𝔫 hsplit_n _ v) _)
      (fun g ↦ qbcProj_conv_wordDown_eq_sum F hd.pos hd8 h2 hσ 𝔫 hsplit_n χ rep₀ g₀ L g) hδ htr]
  have hzero : ∑ c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫),
      ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
        ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
          ((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
            quadRamConjAvg F d 𝔫 (fun g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫)
              (qbcDownPlaces F d g₀.1 L) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L))
              (scalarGL (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))⁻¹ * g))
              (q.out⁻¹ * diagEmb δ * q.out) = 0 :=
    Finset.sum_eq_zero fun c₀ _ ↦ by
      rw [base_orbital_word_eq_zero_of_not_norm F hd hd8 h2 hσ 𝔫 hsplit_n g₀ L hδ htr hnot_loc
        (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)), mul_zero]
  rw [hzero, mul_zero, mul_zero]

lemma baseOrbAt_word_eq_zero_of_not_range [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (c'' : ConjClasses (GL (Fin 2) F ⧸ (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫))))
    (hnot : ConjClasses.map (QuotientGroup.map (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫))
        (quadCenterNormSub F d 𝔫) (MonoidHom.id _) inf_le_left) c'' ∉ Set.range (quadNormClassMap F d 𝔫)) :
    let g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid} := ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩
    let φ_F := gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
      (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L)
    baseOrbAt F k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ_F) c''.out.out = 0 := by
  intro g₀ φ_F
  by_contra hne
  have htr_fn := supportedOnTrUnitDetPos_qbcProj_conv_wordDown F (k := k) hd.pos hd8 h2 hσ 𝔫 hsplit_n
    χ rep₀ hv₀_dvd hv₀ hg₀ L
  obtain ⟨hδ'', htr''⟩ := isEll_and_tr_ne_zero_of_baseOrbAt_ne_zero F 𝔫 (quadRamModulus F d 𝔫) v₀ htr_fn hne
  let cN := ConjClasses.map (QuotientGroup.map (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫))
    (quadCenterNormSub F d 𝔫) (MonoidHom.id _) inf_le_left) c''
  obtain ⟨h, z, hzN, hrel⟩ := conjClasses_map_rep_rel F inf_le_left (c_sub := c'') (c_sup := cN) rfl
  have hinv := isTIE_and_tr_ne_zero_of_conj_Z (quadCenterNormSub_le_gl2CenterUnits F d 𝔫 hzN) hrel
  have hnot_loc : ∃ (w : New.FinPlace (quadExtField F d))
      (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w),
      ¬ IsLocalTwistedNormAt F d w hwσ c''.out.out := by
    by_contra! hloc
    obtain ⟨γ, hγnorm⟩ := exists_twistedNorm_of_isLocalTwistedNorm F hd h2 hσ hδ'' hloc
    obtain ⟨z₀, hz₀, hznorm⟩ := hzN
    let mh := Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) h
    let γ' := mh * γ * (quadSigmaGL2 F d mh)⁻¹ * z₀
    have hγ' : quadTwistedNormGL2 F d γ' =
        Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) cN.out.out := by
      have hconj := quadTwistedNormGL2_twistedConj F hσ mh γ
      have hz₀_comm : ∀ g : GL (Fin 2) (quadExtField F d), z₀ * g = g * z₀ := fun g ↦
        gl2CenterUnitsIn_comm_gl2 hz₀ g
      have hcalc : (mh * γ * (quadSigmaGL2 F d mh)⁻¹ * z₀) *
            (quadSigmaGL2 F d (mh * γ * (quadSigmaGL2 F d mh)⁻¹) * quadSigmaGL2 F d z₀) =
          ((mh * γ * (quadSigmaGL2 F d mh)⁻¹) *
            quadSigmaGL2 F d (mh * γ * (quadSigmaGL2 F d mh)⁻¹)) * (z₀ * quadSigmaGL2 F d z₀) := by
        calc _
            = (mh * γ * (quadSigmaGL2 F d mh)⁻¹) *
                ((z₀ * quadSigmaGL2 F d (mh * γ * (quadSigmaGL2 F d mh)⁻¹)) *
                  quadSigmaGL2 F d z₀) := by group
          _ = (mh * γ * (quadSigmaGL2 F d mh)⁻¹) *
                ((quadSigmaGL2 F d (mh * γ * (quadSigmaGL2 F d mh)⁻¹) * z₀) *
                  quadSigmaGL2 F d z₀) := by rw [hz₀_comm]
          _ = _ := by group
      have hz_prod : z₀ * quadSigmaGL2 F d z₀ = quadTwistedNormGL2 F d z₀ := rfl
      dsimp only [γ', quadTwistedNormGL2]
      rw [map_mul (quadSigmaGL2 F d) _ z₀, hcalc]
      conv_lhs at hconj => dsimp only [quadTwistedNormGL2]
      rw [hconj, hγnorm, hz_prod, ← hznorm, ← map_inv, ← map_mul, ← map_mul, ← map_mul, hrel]
    exact hnot ((quadNormClassMap_range_iff F hd h2 hσ 𝔫 cN).mpr ⟨hinv.1.mp hδ'', hinv.2.mp htr'',
      fun w hwσ ↦ isLocalTwistedNormAt_of_twistedNorm F hσ w hwσ (by rw [← hγ', one_mul, inv_one, mul_one])⟩)
  exact hne (baseOrbAt_word_eq_zero_of_not_loc F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀ g₀ L hsq hδ'' htr'' hnot_loc)

end BaseOrbitalFiber

end Lib.HilbertGalois
