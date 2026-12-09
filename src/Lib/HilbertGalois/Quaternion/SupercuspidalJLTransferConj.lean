module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferEmbed
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.Quaternion.FiniteRamification
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Conjugacy bijection between `IsIndefElliptic` classes of `D_{v₀}` and `v₀`-elliptic classes of `D_∞`

Provides:
- `exists_indef_of_def_elliptic`: `v₀`-elliptic non-central `δ ∈ D_∞ˣ` embeds into `D_{v₀}ˣ`,
- `exists_def_of_indef_elliptic`: `IsIndefElliptic` `δ' ∈ D_{v₀}ˣ` embeds into `D_∞ˣ`,
- `conjClasses_indef_to_def`: bijection between elliptic conjugacy classes mod center.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma mem_comap_asIdeal_conj {A B : Type*} [Field A] [NumberField A] [Field B] [NumberField B]
    (f : A →+* B) (w : New.FinPlace B) (x : 𝓞 A) :
    x ∈ (w.comap f).asIdeal ↔ ∃ y ∈ w.asIdeal, (y : B) = f (x : A) := by
  let : Algebra A B := f.toAlgebra
  change x ∈ (w.under (𝓞 A)).asIdeal ↔ _
  simp only [HeightOneSpectrum.under_asIdeal, Ideal.mem_under]
  have hcoe : ((algebraMap (𝓞 A) (𝓞 B) x : 𝓞 B) : B) = f (x : A) := by
    change algebraMap (𝓞 B) B (algebraMap (𝓞 A) (𝓞 B) x) = algebraMap A B (algebraMap (𝓞 A) A x)
    rw [← IsScalarTower.algebraMap_apply (𝓞 A) (𝓞 B) B x,
      IsScalarTower.algebraMap_apply (𝓞 A) A B x]
  refine ⟨fun h ↦ ⟨algebraMap (𝓞 A) (𝓞 B) x, h, hcoe⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  convert hy; ext; exact hcoe.trans hyx.symm

private lemma finPlace_comap_symm_conj {A B : Type*} [Field A] [NumberField A] [Field B] [NumberField B]
    (e : A ≃+* B) (w : New.FinPlace B) : (w.comap e.toRingHom).comap e.symm.toRingHom = w := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
  rw [mem_comap_asIdeal_conj]
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hyz⟩ := (mem_comap_asIdeal_conj _ _ _).mp hz
    convert hy; ext; calc (x : B) = e (e.symm (x : B)) := (e.apply_symm_apply _).symm
      _ = e (z : A) := congrArg e hzx.symm
      _ = (y : B) := hyz.symm
  · intro hx
    let : Algebra B A := e.symm.toRingHom.toAlgebra
    have hz : ((algebraMap (𝓞 B) (𝓞 A) x : 𝓞 A) : A) = e.symm (x : B) := by
      change algebraMap (𝓞 A) A (algebraMap (𝓞 B) (𝓞 A) x) = algebraMap B A (algebraMap (𝓞 B) B x)
      rw [← IsScalarTower.algebraMap_apply (𝓞 B) (𝓞 A) A x,
        IsScalarTower.algebraMap_apply (𝓞 B) B A x]
    exact ⟨algebraMap (𝓞 B) (𝓞 A) x, (mem_comap_asIdeal_conj _ _ _).mpr
      ⟨x, hx, by rw [hz]; exact (e.apply_symm_apply _).symm⟩, hz⟩

private lemma conic_over_quadratic_ramAt_one {F₀ : Type} [Field F₀] [NumberField F₀]
    (D₀ : QuatAlg F₀) (v₀ : New.FinPlace F₀)
    (hsplit_ne : ∀ v : New.FinPlace F₀, v ≠ v₀ → D₀.IsSplitAtFinPlace v)
    {d : F₀} (hd_sq : ¬ IsSquare d)
    (hd_loc : ¬ IsSquare (algebraMap F₀ (New.LocField v₀) d))
    (h_empty_real : IsEmpty (QuadraticAlgebra F₀ d 0 →+* ℝ)) :
    ∃ x y : QuadraticAlgebra F₀ d 0,
      algebraMap F₀ (QuadraticAlgebra F₀ d 0) D₀.a * x ^ 2 +
        algebraMap F₀ (QuadraticAlgebra F₀ d 0) D₀.b * y ^ 2 = 1 := by
  let L₀ := QuadraticAlgebra F₀ d 0
  have : Fact (¬ IsSquare d) := ⟨hd_sq⟩
  have : NumberField L₀ := NumberField.of_module_finite F₀ _
  let DL : QuatAlg L₀ := ⟨algebraMap F₀ L₀ D₀.a, algebraMap F₀ L₀ D₀.b,
    (map_ne_zero _).mpr D₀.ha, (map_ne_zero _).mpr D₀.hb⟩
  have hsub : DL.ramFinPlaces ⊆ {w : New.FinPlace L₀ | w.below F₀ = v₀} := fun w hw ↦ by
    by_contra hne
    obtain ⟨x₀, y₀, hxy₀⟩ := (D₀.isSplitAtFinPlace_iff (w.below F₀)).mp (hsplit_ne _ hne)
    let f : New.LocField (w.below F₀) →+* New.LocField w := New.locMap (algebraMap F₀ L₀) rfl
    apply hw
    refine (DL.isSplitAtFinPlace_iff w).mpr ⟨f x₀, f y₀, ?_⟩
    have h1 := congrArg f hxy₀
    simpa [f, DL, New.locMap_algebraMap] using h1
  let e_primes : {w : New.FinPlace L₀ | w.below F₀ = v₀} ≃ v₀.asIdeal.primesOver (𝓞 L₀) :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w.asIdeal, w.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩⟩
      invFun := fun Q ↦ ⟨⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot Q.1⟩,
        HeightOneSpectrum.ext Q.2.2.over.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin_fib : {w : New.FinPlace L₀ | w.below F₀ = v₀}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e_primes.symm)
  have hcard_le : Set.ncard DL.ramFinPlaces ≤ 1 :=
    (Set.ncard_le_ncard hsub hfin_fib).trans (ncard_primesOver_le_one_of_not_isSquare_loc v₀ hd_sq hd_loc)
  have heven : Even (Set.ncard DL.ramFinPlaces) := by
    let φ : L₀ →ₐ[ℚ] New.Ω := IsAlgClosed.lift
    let K := φ.fieldRange; let e : L₀ ≃+* K := φ.equivFieldRange.toRingEquiv
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    have : Module.Finite ℚ K := Module.Finite.equiv φ.equivFieldRange.toLinearEquiv
    have : NumberField K := {}
    have hk_empty : IsEmpty (K →+* ℝ) := ⟨fun ψ ↦ h_empty_real.false (ψ.comp e.toRingHom)⟩
    let DK : QuatAlg K := ⟨e DL.a, e DL.b, e.map_ne_zero_iff.mpr DL.ha, e.map_ne_zero_iff.mpr DL.hb⟩
    have hevK := even_ramFinPlaces_of_isEmpty_real_type hk_empty DK
    let χ : New.FinPlace L₀ ≃ New.FinPlace K :=
      { toFun := fun v ↦ New.FinPlace.comap e.symm.toRingHom v
        invFun := fun w ↦ New.FinPlace.comap e.toRingHom w
        left_inv := fun v ↦ finPlace_comap_symm_conj e.symm v
        right_inv := fun w ↦ finPlace_comap_symm_conj e w }
    have hsplit (w : New.FinPlace K) : DL.IsSplitAtFinPlace (χ.symm w) ↔ DK.IsSplitAtFinPlace w := by
      rw [DL.isSplitAtFinPlace_iff, DK.isSplitAtFinPlace_iff]
      constructor
      · rintro ⟨x, y, hxy⟩; let f : New.LocField (χ.symm w) →+* New.LocField w := New.locMap e.toRingHom rfl
        refine ⟨f x, f y, ?_⟩
        calc algebraMap K (New.LocField w) DK.a * (f x) ^ 2 + algebraMap K (New.LocField w) DK.b * (f y) ^ 2
            = f (algebraMap L₀ (New.LocField (χ.symm w)) DL.a * x ^ 2 +
                algebraMap L₀ (New.LocField (χ.symm w)) DL.b * y ^ 2) := by
              simp [f, DK, New.locMap_algebraMap]
          _ = 1 := by rw [hxy, map_one]
      · rintro ⟨x, y, hxy⟩
        let g : New.LocField w →+* New.LocField (χ.symm w) := New.locMap e.symm.toRingHom (finPlace_comap_symm_conj e w)
        refine ⟨g x, g y, ?_⟩
        calc algebraMap L₀ (New.LocField (χ.symm w)) DL.a * (g x) ^ 2 +
              algebraMap L₀ (New.LocField (χ.symm w)) DL.b * (g y) ^ 2
            = g (algebraMap K (New.LocField w) DK.a * x ^ 2 + algebraMap K (New.LocField w) DK.b * y ^ 2) := by
              simp [g, DK, New.locMap_algebraMap]
          _ = 1 := by rw [hxy, map_one]
    have himg : DL.ramFinPlaces = χ.symm '' DK.ramFinPlaces := by
      ext v; constructor
      · intro h; exact ⟨χ v, by simpa [QuatAlg.ramFinPlaces, ← hsplit (χ v), χ.left_inv v] using h, χ.left_inv v⟩
      · rintro ⟨w, hw, rfl⟩; simpa [QuatAlg.ramFinPlaces, hsplit w] using hw
    rwa [himg, Set.ncard_image_of_injective _ χ.symm.injective]
  have hzero : Set.ncard DL.ramFinPlaces = 0 := by
    obtain ⟨m, hm⟩ := heven; omega
  have hfin_split : ∀ w : New.FinPlace L₀, DL.IsSplitAtFinPlace w := fun w ↦ by
    by_contra hns
    have hmem : w ∈ DL.ramFinPlaces := hns
    rw [(Set.ncard_eq_zero DL.finite_ramFinPlaces).mp hzero] at hmem
    exact hmem
  let aL : L₀ := DL.a; let bL : L₀ := DL.b
  have haL : aL ≠ 0 := DL.ha; have hbL : bL ≠ 0 := DL.hb
  by_cases ha_sq : IsSquare aL
  · obtain ⟨s, hs⟩ := ha_sq
    have hs0 : s ≠ 0 := fun h ↦ haL (by rw [hs, h, mul_zero])
    refine ⟨s⁻¹, 0, ?_⟩
    change aL * s⁻¹ ^ 2 + bL * 0 ^ 2 = 1
    rw [zero_pow two_ne_zero, mul_zero, add_zero, hs, inv_pow,
      show s * s = s ^ 2 from (sq s).symm, mul_inv_cancel₀ (pow_ne_zero 2 hs0)]
  · let E₀ := QuadraticAlgebra L₀ aL 0
    have : Fact (¬ IsSquare aL) := ⟨ha_sq⟩
    have : NumberField E₀ := NumberField.of_module_finite L₀ _
    have : Algebra.IsQuadraticExtension L₀ E₀ := .mk (QuadraticAlgebra.finrank_eq_two aL 0)
    have hnorm (z : E₀) : Algebra.norm L₀ z = z.norm := QuadraticAlgebra.det_toLinearMap_eq_norm z
    have h_pos : New.IsTotallyPositive bL := fun φ ↦ False.elim (h_empty_real.false φ)
    have h_loc : ∀ w : New.FinPlace L₀, algebraMap L₀ (New.LocField w) bL ∈
        closure (Set.range fun y : E₀ ↦ algebraMap L₀ (New.LocField w) (Algebra.norm L₀ y)) := by
      intro w
      obtain ⟨x₀, y₀, hxy₀⟩ := (DL.isSplitAtFinPlace_iff w).mp (hfin_split w)
      let x₁ : New.LocField w := x₀; let y₁ : New.LocField w := y₀
      let aw : New.LocField w := algebraMap L₀ (New.LocField w) aL
      let bw : New.LocField w := algebraMap L₀ (New.LocField w) bL
      let g : New.LocField w × New.LocField w → New.LocField w := fun p ↦ p.1 ^ 2 - aw * p.2 ^ 2
      have h_mem (u₀ v₀ : New.LocField w) : g (u₀, v₀) ∈
          closure (Set.range fun y : E₀ ↦ algebraMap L₀ (New.LocField w) (Algebra.norm L₀ y)) := by
        refine map_mem_closure (by fun_prop : Continuous g)
          ((w.denseRange_algebraMap L₀).prodMap (w.denseRange_algebraMap L₀) (u₀, v₀)) ?_
        rintro _ ⟨p, rfl⟩
        exact ⟨⟨p.1, p.2⟩, by simp [g, hnorm, QuadraticAlgebra.norm_def, aw, sq]; ring⟩
      by_cases hy₁ : y₁ = 0
      · have hax : aw * x₁ ^ 2 = 1 := by
          change y₀ = 0 at hy₁
          dsimp [aw, x₁]; rw [hy₁, zero_pow two_ne_zero, mul_zero, add_zero] at hxy₀; exact hxy₀
        have hbw : bw = g ((bw + 1) / 2, x₁ * (bw - 1) / 2) := by
          dsimp [g]; rw [show aw * (x₁ * (bw - 1) / 2) ^ 2 = (aw * x₁ ^ 2) * ((bw - 1) / 2) ^ 2 by ring, hax]
          ring
        change bw ∈ _; rw [hbw]; exact h_mem _ _
      · have hbw : bw = g (y₁⁻¹, x₁ / y₁) := by
          dsimp [g]; field_simp [hy₁]; linear_combination hxy₀
        change bw ∈ _; rw [hbw]; exact h_mem _ _
    obtain ⟨z, hz⟩ := New.hasse_norm (K := L₀) (L := E₀) (Units.mk0 bL hbL) h_loc h_pos
    have hzn : z.val.re ^ 2 - aL * z.val.im ^ 2 = bL := by
      have h1 : Algebra.norm L₀ z.val = bL := by simpa using congrArg Units.val hz
      rw [hnorm, QuadraticAlgebra.norm_def] at h1; linear_combination h1
    by_cases hre : z.val.re = 0
    · have him : z.val.im ≠ 0 := fun h ↦ hbL (by rw [hre, h] at hzn; simpa using hzn.symm)
      refine ⟨(1 + aL) / (2 * aL), (1 - aL) / (2 * aL * z.val.im), ?_⟩
      field_simp [haL, him]; rw [hre] at hzn; linear_combination -(1 - aL) ^ 2 * hzn
    · refine ⟨z.val.im / z.val.re, (z.val.re)⁻¹, ?_⟩
      field_simp [hre]; linear_combination -hzn

private lemma quat_split_has_trace_norm_conj {k : Type*} [Field k] [CharZero k] (D : QuatAlg k)
    (hsplit : ∃ x y : k, D.a * x ^ 2 + D.b * y ^ 2 = 1) (T N : k) :
    ∃ δ : D.Carrier, D.trd δ = T ∧ D.nrd δ = N := by
  obtain ⟨x, y, hxy⟩ := hsplit
  let e := quatSplitOfConic D.ha D.hb hxy
  refine ⟨e.symm !![0, -N; 1, T], by change 2 * ((0 + T) / 2) = T; ring, ?_⟩
  have hx2 : x ^ 2 = (1 - D.b * y ^ 2) / D.a := by field_simp [D.ha]; linear_combination hxy
  simp [QuatAlg.nrd, quatNrd, e, quatSplitOfConic]; field_simp [D.ha, D.hb]; ring_nf
  rw [hx2]; field_simp [D.ha]; ring

theorem exists_indef_of_def_elliptic (D_inf D_v₀ : QuatAlg F) (hdef : D_inf.IsDefiniteQuat)
    (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F) (hram : D_v₀.ramFinPlaces = {v₀})
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits) (hell : IsEllipticAtPlace D_inf v₀ δ) :
    ∃ δ' : D_v₀.Carrierˣ,
      D_v₀.trd δ'.val = D_inf.trd δ.val ∧ D_v₀.nrd δ'.val = D_inf.nrd δ.val ∧
      IsIndefElliptic D_v₀ τ₀ δ' := by
  have hneg (τ : InfinitePlace F) :
      (realEmb τ (D_inf.trd δ.val)) ^ 2 < 4 * realEmb τ (D_inf.nrd δ.val) := by
    let x : D_inf.Carrier := ⟨0, δ.val.imI, δ.val.imJ, δ.val.imK⟩
    have hdiff : 4 * realEmb τ (D_inf.nrd δ.val) - (realEmb τ (D_inf.trd δ.val)) ^ 2 =
        4 * realEmb τ (D_inf.nrd x) := by simp [x, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]; ring
    obtain ⟨hnn, hz⟩ := realEmb_nrd_nonneg_of_ram (hdef τ) x
    refine lt_of_sub_pos (lt_of_le_of_ne (by rw [hdiff]; positivity) (Ne.symm fun h0 ↦ hnc ?_))
    have hx0 := hz (by rw [hdiff] at h0; linarith)
    have hxi : δ.val.imI = 0 := congrArg QuaternionAlgebra.imI hx0
    have hxj : δ.val.imJ = 0 := congrArg QuaternionAlgebra.imJ hx0
    have hxk : δ.val.imK = 0 := congrArg QuaternionAlgebra.imK hx0
    exact ⟨Units.mk0 δ.val.re fun hr ↦ δ.ne_zero (QuaternionAlgebra.ext hr hxi hxj hxk),
      Units.ext (QuaternionAlgebra.ext rfl hxi.symm hxj.symm hxk.symm)⟩
  let φ₀ : F →+* ℂ := τ₀.embedding; let F₀ : Type := φ₀.fieldRange
  let e : F ≃+* F₀ := RingEquiv.ofBijective (φ₀.codRestrict φ₀.fieldRange.toSubring fun x ↦ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ φ₀.injective (congrArg Subtype.val h), fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  let eAlg : F ≃ₐ[ℚ] F₀ := { e with commutes' := fun q ↦ by simp }
  have : Module.Finite ℚ F₀ := Module.Finite.equiv eAlg.toLinearEquiv
  have : NumberField F₀ := NumberField.of_module_finite ℚ F₀
  let D₀ : QuatAlg F₀ := ⟨e D_v₀.a, e D_v₀.b, e.map_ne_zero_iff.mpr D_v₀.ha, e.map_ne_zero_iff.mpr D_v₀.hb⟩
  let v₀' : New.FinPlace F₀ := v₀.comap e.symm.toRingHom
  have hsplit_ne (w₀ : New.FinPlace F₀) (hw₀ : w₀ ≠ v₀') : D₀.IsSplitAtFinPlace w₀ := by
    let w : New.FinPlace F := w₀.comap e.toRingHom
    have hne : w ≠ v₀ := fun h ↦ hw₀ (by
      rw [← finPlace_comap_symm_conj e w₀]
      change New.FinPlace.comap e.symm.toRingHom w = v₀'
      rw [h])
    have hw_sp : D_v₀.IsSplitAtFinPlace w := by
      by_contra hns; have hm : w ∈ D_v₀.ramFinPlaces := hns; rw [hram] at hm; exact hne hm
    obtain ⟨x, y, hxy⟩ := (D_v₀.isSplitAtFinPlace_iff w).mp hw_sp
    let g : New.LocField w →+* New.LocField w₀ := New.locMap e.toRingHom rfl
    refine (D₀.isSplitAtFinPlace_iff w₀).mpr ⟨g x, g y, ?_⟩
    simpa [g, D₀, New.locMap_algebraMap] using congrArg g hxy
  let T₀ := e (D_inf.trd δ.val); let N₀ := e (D_inf.nrd δ.val)
  let d₀ := (T₀ ^ 2 - 4 * N₀) / 4
  have h_real₀ (ψ : F₀ →+* ℝ) : ψ d₀ < 0 := by
    let τ := InfinitePlace.mk (Complex.ofRealHom.comp (ψ.comp e.toRingHom))
    have h_emb (x : F) : realEmb τ x = ψ (e x) := by
      have hmk := NumberField.InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding τ)
      have hc : ComplexEmbedding.conjugate τ.embedding = τ.embedding :=
        NumberField.ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal τ))
      have hτ : τ.embedding = Complex.ofRealHom.comp (ψ.comp e.toRingHom) :=
        hmk.elim id fun h ↦ by rwa [hc] at h
      exact Complex.ofReal_injective (by
        change ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal τ) x : ℝ) : ℂ) = _; rw [InfinitePlace.embedding_of_isReal_apply, hτ]; rfl)
    have hlt := hneg τ
    simp only [d₀, T₀, N₀, map_div₀, map_sub, map_pow, map_mul, map_ofNat]
    rw [← h_emb, ← h_emb]; linarith
  have hd_sq : ¬ IsSquare d₀ := fun ⟨r, hr⟩ ↦ by
    have h1 := h_real₀ ((realEmb τ₀).comp e.symm.toRingHom)
    have h2 : ((realEmb τ₀).comp e.symm.toRingHom) d₀ = (((realEmb τ₀).comp e.symm.toRingHom) r) ^ 2 := by rw [hr, map_mul, sq]
    linarith [sq_nonneg (((realEmb τ₀).comp e.symm.toRingHom) r)]
  have hd_loc : ¬ IsSquare (algebraMap F₀ (New.LocField v₀') d₀) := fun ⟨r, hr⟩ ↦
    not_isSquare_disc_of_isEllipticAtPlace hell ⟨New.locMap e.symm.toRingHom (rfl : v₀.comap e.symm.toRingHom = v₀') r, by
      have h1 := congrArg (New.locMap e.symm.toRingHom (rfl : v₀.comap e.symm.toRingHom = v₀')) hr
      rw [New.locMap_algebraMap, map_mul] at h1
      simpa [d₀, T₀, N₀, map_ofNat] using h1⟩
  have h_empty_real : IsEmpty (QuadraticAlgebra F₀ d₀ 0 →+* ℝ) := ⟨fun ψ ↦ by
    have h1 : ψ (algebraMap F₀ (QuadraticAlgebra F₀ d₀ 0) d₀) < 0 :=
      h_real₀ (ψ.comp (algebraMap F₀ (QuadraticAlgebra F₀ d₀ 0)))
    have hsq : ψ QuadraticAlgebra.omega ^ 2 = ψ (algebraMap F₀ _ d₀) := by
      rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp
    linarith [sq_nonneg (ψ QuadraticAlgebra.omega), hsq]⟩
  obtain ⟨x, y, hxy⟩ := conic_over_quadratic_ramAt_one D₀ v₀' hsplit_ne hd_sq hd_loc h_empty_real
  let L₀ := QuadraticAlgebra F₀ d₀ 0
  have : Fact (¬ IsSquare d₀) := ⟨hd_sq⟩
  let q₁ : D₀.Carrier := ⟨0, x.re, y.re, 0⟩; let q₂ : D₀.Carrier := ⟨0, x.im, y.im, 0⟩
  have hre_conic : D₀.a * (x.re ^ 2 + d₀ * x.im ^ 2) + D₀.b * (y.re ^ 2 + d₀ * y.im ^ 2) = 1 := by
    have h := congrArg QuadraticAlgebra.re hxy; simp [sq, QuadraticAlgebra.re_one] at h; linear_combination h
  have him_conic : D₀.a * x.re * x.im + D₀.b * y.re * y.im = 0 := by
    have h := congrArg QuadraticAlgebra.im hxy; simp [sq, QuadraticAlgebra.im_one] at h; linear_combination h / 2
  obtain ⟨δ₀, htr₀, hnrd₀⟩ : ∃ δ₀ : D₀.Carrier, D₀.trd δ₀ = T₀ ∧ D₀.nrd δ₀ = N₀ := by
    by_cases hn2 : D₀.nrd q₂ = 0
    · have hn' : D₀.a * x.im ^ 2 + D₀.b * y.im ^ 2 = 0 := by
        have h : (q₂ * star q₂).re = 0 := hn2; simp [q₂] at h; linear_combination -h
      by_cases hq2 : q₂ = 0
      · have hx_im : x.im = 0 := congrArg QuaternionAlgebra.imI hq2
        have hy_im : y.im = 0 := congrArg QuaternionAlgebra.imJ hq2
        exact quat_split_has_trace_norm_conj D₀ ⟨x.re, y.re, by
          simpa [hx_im, hy_im] using hre_conic⟩ T₀ N₀
      · have hy1 : y.im ≠ 0 := fun h ↦ hq2 (QuaternionAlgebra.ext rfl
          (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by rw [h, zero_pow two_ne_zero, mul_zero, add_zero] at hn'; exact hn')).resolve_left D₀.ha)) h rfl)
        have hx1 : x.im ≠ 0 := fun h ↦ hy1 (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by rw [h, zero_pow two_ne_zero, mul_zero, zero_add] at hn'; exact hn')).resolve_left D₀.hb))
        refine quat_split_has_trace_norm_conj D₀ ⟨(1 + D₀.a) / (2 * D₀.a), (1 - D₀.a) * y.im / (2 * D₀.a * x.im), ?_⟩ T₀ N₀
        have hb_eq : D₀.b * y.im ^ 2 = -(D₀.a * x.im ^ 2) := by linear_combination hn'
        rw [show D₀.b * ((1 - D₀.a) * y.im / (2 * D₀.a * x.im)) ^ 2 = (D₀.b * y.im ^ 2) * ((1 - D₀.a) / (2 * D₀.a * x.im)) ^ 2 by ring, hb_eq]
        field_simp [D₀.ha, hx1]; ring
    · let δm : D₀.Carrier := (1 + q₁) * ((D₀.nrd q₂)⁻¹ • star q₂)
      have hre0 : δm.re = 0 := by
        have hδm : δm = (D₀.nrd q₂)⁻¹ • ((1 + q₁) * star q₂) :=
          Algebra.mul_smul_comm (D₀.nrd q₂)⁻¹ (1 + q₁) (star q₂)
        have h : δm.re = (D₀.nrd q₂)⁻¹ * (-(D₀.a * x.re * x.im + D₀.b * y.re * y.im)) := by
          rw [hδm, QuaternionAlgebra.re_smul, smul_eq_mul]
          simp only [q₁, q₂, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_add,
            QuaternionAlgebra.re_one, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_one,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_add,
            QuaternionAlgebra.imK_one, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
            QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
          ring
        rw [h, him_conic, neg_zero, mul_zero]
      have hmul : q₂ * ((D₀.nrd q₂)⁻¹ • star q₂) = 1 := by
        simp only [Algebra.mul_smul_comm]; rw [QuaternionAlgebra.mul_star_eq_coe]
        change (D₀.nrd q₂)⁻¹ • algebraMap F₀ D₀.Carrier (D₀.nrd q₂) = 1
        rw [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hn2, one_smul]
      have hn2inv : D₀.nrd ((D₀.nrd q₂)⁻¹ • star q₂) = (D₀.nrd q₂)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [← map_mul D₀.nrd, hmul, map_one])
      have hnrd_δm : D₀.nrd δm = -d₀ := by
        have h1q1 : D₀.nrd (1 + q₁) = 1 - (D₀.a * x.re ^ 2 + D₀.b * y.re ^ 2) := by simp [QuatAlg.nrd, quatNrd, q₁]; ring
        have hnq2 : D₀.nrd q₂ = -(D₀.a * x.im ^ 2 + D₀.b * y.im ^ 2) := by simp [QuatAlg.nrd, quatNrd, q₂]; ring
        rw [show δm = (1 + q₁) * ((D₀.nrd q₂)⁻¹ • star q₂) from rfl, map_mul, hn2inv, h1q1,
          show 1 - (D₀.a * x.re ^ 2 + D₀.b * y.re ^ 2) = -d₀ * D₀.nrd q₂ by rw [hnq2]; linear_combination -hre_conic,
          mul_assoc, mul_inv_cancel₀ hn2, mul_one]
      refine ⟨algebraMap F₀ D₀.Carrier (T₀ / 2) + δm, by change 2 * (T₀ / 2 + δm.re) = T₀; rw [hre0, add_zero]; ring, ?_⟩
      have hs : D₀.nrd (algebraMap F₀ D₀.Carrier (T₀ / 2) + δm) = (T₀ / 2) ^ 2 + D₀.nrd δm := by
        simp [QuatAlg.nrd, quatNrd, hre0]; ring
      rw [hs, hnrd_δm]; dsimp [d₀]; ring
  let δ' : D_v₀.Carrier := ⟨e.symm δ₀.re, e.symm δ₀.imI, e.symm δ₀.imJ, e.symm δ₀.imK⟩
  have htr' : D_v₀.trd δ' = D_inf.trd δ.val := by simpa [δ', QuatAlg.trd, quatTrd, map_ofNat, T₀] using congrArg e.symm htr₀
  have hnrd' : D_v₀.nrd δ' = D_inf.nrd δ.val := by simpa [δ', QuatAlg.nrd, quatNrd, D₀, N₀] using congrArg e.symm hnrd₀
  have hN : D_inf.nrd δ.val ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 := congrArg (fun u : D_inf.Carrierˣ ↦ D_inf.nrd u.val) (mul_inv_cancel δ)
    simp only [Units.val_mul, Units.val_one, map_mul, map_one, h0, zero_mul] at h1; exact h1.symm)
  let δ'_inv : D_v₀.Carrier := (D_inf.nrd δ.val)⁻¹ • star δ'
  have hmul₁ : δ' * δ'_inv = 1 := by
    simp only [δ'_inv, Algebra.mul_smul_comm]; rw [QuaternionAlgebra.mul_star_eq_coe]
    change (D_inf.nrd δ.val)⁻¹ • algebraMap F D_v₀.Carrier (D_v₀.nrd δ') = 1
    rw [hnrd', Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have hmul₂ : δ'_inv * δ' = 1 := by
    simp only [δ'_inv, Algebra.smul_mul_assoc]; rw [QuaternionAlgebra.star_mul_eq_coe]
    rw [show (star δ' * δ').re = D_v₀.nrd δ' from by simp [QuatAlg.nrd, quatNrd]]
    change (D_inf.nrd δ.val)⁻¹ • algebraMap F D_v₀.Carrier (D_v₀.nrd δ') = 1
    rw [hnrd', Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hN, one_smul]
  refine ⟨⟨δ', δ'_inv, hmul₁, hmul₂⟩, htr', hnrd', ?_⟩
  change (realEmb τ₀ (D_v₀.trd δ')) ^ 2 < 4 * realEmb τ₀ (D_v₀.nrd δ'); rw [htr', hnrd']; exact hneg τ₀

end Lib.HilbertGalois.SJL
