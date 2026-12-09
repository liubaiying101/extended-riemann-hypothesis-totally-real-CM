module

public import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Lib.HilbertModularForms.Hecke.CosetDecomp
import Lib.HilbertModularForms.Newforms.ULevelLower
import Lib.HilbertModularForms.Newforms.ULevelLowerAux
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Shared helpers (`rSub`, `downU`, `toLocalGL`, `diagGL_unif_conj_mem`) for Casselman intertwining
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma rightTranslate_comp (g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (v : AdelicFn F) :
    rightTranslate g₁ (rightTranslate g₂ v) = rightTranslate (g₁ * g₂) v := by
  ext z x; simp [rightTranslate, mul_assoc]

abbrev rSub {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F}
    (g : GL (Fin 2) (New.LocField 𝔭)) (v : localSubrep 𝔭 f) : localSubrep 𝔭 f :=
  ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1, rightTranslate_mem_localSubrep 𝔭 f g v.2⟩

omit [NumberField.IsTotallyReal F] in
lemma rSub_mul {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F}
    (g₁ g₂ : GL (Fin 2) (New.LocField 𝔭)) (v : localSubrep 𝔭 f) :
    rSub (g₁ * g₂) v = rSub g₁ (rSub g₂ v) :=
  Subtype.ext <| by dsimp only; rw [map_mul, ← rightTranslate_comp]

omit [NumberField.IsTotallyReal F] in
lemma rSub_one {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F}
    (v : localSubrep 𝔭 f) : rSub (1 : GL (Fin 2) (New.LocField 𝔭)) v = v :=
  Subtype.ext <| by ext z x; simp [rightTranslate]

omit [NumberField.IsTotallyReal F] in
lemma rSub_zpow_eigen {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F}
    (L : localSubrep 𝔭 f →ₗ[ℂ] ℂ) (g : GL (Fin 2) (New.LocField 𝔭))
    {c : ℂ} (hc : c ≠ 0) (hL : ∀ v, L (rSub g v) = c * L v) :
    ∀ (n : ℤ) (v : localSubrep 𝔭 f), L (rSub (g ^ n) v) = c ^ n * L v := by
  have hnat : ∀ (m : ℕ) (v : localSubrep 𝔭 f), L (rSub (g ^ m) v) = c ^ m * L v := fun m ↦ by
    induction m with
    | zero => intro v; simp [rSub_one]
    | succ m ih => intro v; rw [pow_succ', rSub_mul, hL, ih, pow_succ', mul_assoc]
  have hinv : ∀ v, L (rSub g⁻¹ v) = c⁻¹ * L v := fun v ↦
    (eq_inv_mul_iff_mul_eq₀ hc).mpr (by rw [← hL, ← rSub_mul, mul_inv_cancel, rSub_one])
  have hnat_inv : ∀ (m : ℕ) (v : localSubrep 𝔭 f), L (rSub ((g⁻¹) ^ m) v) = c⁻¹ ^ m * L v :=
    fun m ↦ by
      induction m with
      | zero => intro v; simp [rSub_one]
      | succ m ih => intro v; rw [pow_succ', rSub_mul, hinv, ih, pow_succ', mul_assoc]
  intro n v; cases n with
  | ofNat m => simpa using hnat m v
  | negSucc m => simpa [zpow_negSucc, ← inv_pow] using hnat_inv (m + 1) v

omit [NumberField.IsTotallyReal F] in
lemma diagGL_fst_zpow {𝔭 : HeightOneSpectrum (𝓞 F)} (w : (New.LocField 𝔭)ˣ) (n : ℤ) :
    (TauCeti.diagGL ![w, 1]) ^ n = TauCeti.diagGL ![w ^ n, 1] := by
  have hnat : ∀ (u : (New.LocField 𝔭)ˣ) (m : ℕ),
      (TauCeti.diagGL ![u, 1]) ^ m = TauCeti.diagGL ![u ^ m, 1] := fun u m ↦ by
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_apply]
    | succ m ih =>
      rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  have hinv : (TauCeti.diagGL ![w, 1])⁻¹ = TauCeti.diagGL ![w⁻¹, 1] := inv_eq_of_mul_eq_one_left
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  cases n with
  | ofNat m => simpa using hnat w m
  | negSucc m => rw [zpow_negSucc, ← inv_pow, hinv, hnat w⁻¹ (m + 1), zpow_negSucc, ← inv_pow]

lemma rightTranslate_singlePlace_scalar_localSubrep
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (𝔭 : HeightOneSpectrum (𝓞 F)) {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ)
    {v : AdelicFn F} (hv : v ∈ localSubrep 𝔭 f) (z : (New.LocField 𝔭)ˣ) :
    rightTranslate (singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) z)) v =
      (localCentralChar ψ 𝔭 z : ℂ) • v := by
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨h, rfl⟩
    have hcomm : Matrix.GeneralLinearGroup.scalar (Fin 2) z * h =
        h * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
      ext i j; simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    rw [rightTranslate_comp, ← map_mul, hcomm, map_mul, ← rightTranslate_comp,
      rightTranslate_singlePlace_scalar_eq_localCentralChar 𝔭 hf z, map_smul]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, smul_add, hx, hy]
  | smul c _ _ hx => rw [map_smul, hx, smul_comm]

lemma localSubrep_cuspFormsChar_of_invariant {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} (𝔭 : HeightOneSpectrum (𝓞 F))
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) {v : AdelicFn F}
    (hv : v ∈ localSubrep 𝔭 f) (hinv : v ∈ invariantSubmodule (K1 𝔫)) :
    v ∈ CuspFormsChar k 𝔫 ψ := by
  have hbase : v ∈ automorphicSubmodule k ⊓ holomorphicSubmodule ⊓
      boundedAtCuspsSubmodule ⊓ zeroAtCuspsSubmodule := by
    clear hinv
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨g, rfl⟩
      exact ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ by
        simpa [rightTranslate, mul_assoc] using
          mem_automorphicSubmodule_iff.mp hf.1.1.1.1.1 γ hγ (x * singlePlaceGL 𝔭 g),
        fun x ↦ hf.1.1.1.2 (x * singlePlaceGL 𝔭 g)⟩,
        fun x ↦ hf.1.1.2 (x * singlePlaceGL 𝔭 g)⟩, fun x ↦ hf.2 (x * singlePlaceGL 𝔭 g)⟩
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul c _ _ hx => exact Submodule.smul_mem _ c hx
  have hdiam : ∀ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
      diamond 𝔫 𝔞 v = (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • v := fun 𝔞 ↦ by
    clear hinv hbase
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨g, rfl⟩
      have hcomm : singlePlaceGL 𝔭 g * scalarGL (primeToIdele 𝔫 𝔞) =
          scalarGL (primeToIdele 𝔫 𝔞) * singlePlaceGL 𝔭 g := by
        ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
      have hd := (Submodule.mem_iInf _).1 hf.1.2 𝔞
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hd
      change rightTranslate (scalarGL (primeToIdele 𝔫 𝔞)) (rightTranslate (singlePlaceGL 𝔭 g) f) = _
      rw [rightTranslate_comp, ← hcomm, ← rightTranslate_comp]
      change rightTranslate (singlePlaceGL 𝔭 g) (diamond 𝔫 𝔞 f) = _; rw [hd, map_smul]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, smul_add, hx, hy]
    | smul c _ _ hx => rw [map_smul, hx, smul_comm]
  refine ⟨⟨⟨⟨⟨hbase.1.1.1, hinv⟩, hbase.1.1.2⟩, hbase.1.2⟩, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩,
    hbase.2⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  exact hdiam 𝔞

def toLocalGL (𝔭 : HeightOneSpectrum (𝓞 F)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    GL (Fin 2) (New.LocField 𝔭) :=
  Units.map (RingHom.mapMatrix (New.evalAt 𝔭)).toMonoidHom g

omit [NumberField.IsTotallyReal F] in
lemma singlePlaceGL_toLocalGL_eq {𝔭 : HeightOneSpectrum (𝓞 F)} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hne : ∀ v ≠ 𝔭, ∀ i j, g.1 i j v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v) :
    singlePlaceGL 𝔭 (toLocalGL 𝔭 g) = g := by
  refine Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_
  by_cases hv : v = 𝔭
  · subst hv; rw [singlePlaceGL_apply_self]; rfl
  · rw [singlePlaceGL_apply_ne 𝔭 _ i j hv, hne v hv i j]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

omit [NumberField.IsTotallyReal F] in
lemma heckeU_mem_submod_of_inv {k : ℤ} {𝔫' : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫'.1) {f : AdelicFn F}
    (S : Submodule ℂ (localSubrep 𝔭 f)) (hS : ∀ g (w : localSubrep 𝔭 f), w ∈ S → rSub g w ∈ S)
    {v : localSubrep 𝔭 f} (hv : v ∈ S) (hinv : v.1 ∈ invariantSubmodule (K1 𝔫')) :
    ∃ mem : heckeU k 𝔫' (primeIdeal0 𝔭) v.1 ∈ localSubrep 𝔭 f,
      (⟨heckeU k 𝔫' (primeIdeal0 𝔭) v.1, mem⟩ : localSubrep 𝔭 f) ∈ S := by
  have := Ideal.finiteQuotientOfFreeOfNeBot (primeIdeal0 𝔭).1 𝔭.ne_bot
  let : Fintype (𝓞 F ⧸ (primeIdeal0 𝔭).1) := Fintype.ofFinite (𝓞 F ⧸ (primeIdeal0 𝔭).1)
  have hpr : (primeIdeal0 𝔭).1.IsPrime := 𝔭.isPrime
  let s : localSubrep 𝔭 f := heckeNormFactor k (primeIdeal0 𝔭) • ∑ r : 𝓞 F ⧸ (primeIdeal0 𝔭).1,
    rSub (toLocalGL 𝔭 (heckeCosetRep (primeIdeal0 𝔭) hpr r)) v
  have hs_S : s ∈ S := S.smul_mem _ (Submodule.sum_mem S fun r _ ↦ hS _ v hv)
  have hs_eq : s.1 = heckeU k 𝔫' (primeIdeal0 𝔭) v.1 := by
    rw [Submodule.coe_smul, Submodule.coe_sum, heckeU, heckeT_eq_sum_of_dvd k hpr h𝔭 hinv]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpl : primePlace (primeIdeal0 𝔭) hpr = 𝔭 := HeightOneSpectrum.ext rfl
    have hne : ∀ w ≠ 𝔭, ∀ i j,
        (heckeCosetRep (primeIdeal0 𝔭) hpr r).1 i j w =
          (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j w := fun w hw i j ↦
      heckeCosetRep_apply_ne (primeIdeal0 𝔭) hpr r (hpl.symm ▸ hw) i j
    dsimp only [rSub]; rw [singlePlaceGL_toLocalGL_eq hne]
  exact ⟨hs_eq ▸ s.2, by convert hs_S using 1; exact Subtype.ext hs_eq.symm⟩

def downU (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ℕ → AdelicFn F →ₗ[ℂ] AdelicFn F
  | 0 => LinearMap.id
  | m + 1 => (downU k 𝔫 𝔭 m).comp (heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭))

lemma downU_mem {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {f : AdelicFn F} :
    ∀ (m : ℕ) {h : AdelicFn F}, h ∈ localSubrep 𝔭 f →
      h ∈ CuspFormsChar k (𝔫 * primeIdeal0 𝔭 ^ m)
        (ψ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ m).1))) →
      downU k 𝔫 𝔭 m h ∈ localSubrep 𝔭 f ∧ downU k 𝔫 𝔭 m h ∈ CuspFormsChar k 𝔫 ψ
  | 0, h, hv, hh => ⟨hv, by
    have hd : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (h𝔪 : 𝔪 = 𝔫) (hdiv : 𝔫.1 ∣ 𝔪.1),
        h ∈ CuspFormsChar k 𝔪 (ψ.comp (narrowClassMap hdiv)) → h ∈ CuspFormsChar k 𝔫 ψ := by
      intro 𝔪 h𝔪 hdiv hh'; subst h𝔪
      have hcomp : ψ.comp (narrowClassMap hdiv) = ψ := MonoidHom.ext fun c ↦ by
        obtain ⟨I, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔪) c; simp [narrowClassMap]
      rwa [hcomp] at hh'
    exact hd (mul_one 𝔫) (dvd_mul_right _ _) hh⟩
  | m + 1, h, hv, hh => by
    obtain ⟨hmem, _⟩ := heckeU_mem_submod_of_inv (dvd_trans h𝔭 (dvd_mul_right _ _)) (⊤ : Submodule ℂ _)
      (fun _ _ _ ↦ trivial) (v := ⟨h, hv⟩) trivial (CuspFormsChar_le_CuspForms _ _ _ hh).1.1.1.2
    exact downU_mem h𝔭 m hmem (heckeU_levelLower h𝔭 m hh)

lemma downU_heckeU_comm {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) :
    ∀ (m : ℕ) {h : AdelicFn F},
      h ∈ CuspFormsChar k (𝔫 * primeIdeal0 𝔭 ^ m)
        (ψ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ m).1))) →
      downU k 𝔫 𝔭 m (heckeU k (𝔫 * primeIdeal0 𝔭 ^ m) (primeIdeal0 𝔭) h) =
        heckeU k 𝔫 (primeIdeal0 𝔭) (downU k 𝔫 𝔭 m h)
  | 0, _, _ => by simp [downU]
  | m + 1, h, hh => by
    have hh' := heckeU_levelLower h𝔭 m hh
    have h_eq := heckeU_eq_of_dvd (k := k) (dvd_trans h𝔭 (dvd_mul_right _ _))
      (CuspFormsChar_le_CuspForms _ _ _ hh')
    rw [show (𝔫 * primeIdeal0 𝔭 ^ m) * primeIdeal0 𝔭 = 𝔫 * primeIdeal0 𝔭 ^ (m + 1) by
      rw [pow_succ, mul_assoc]] at h_eq
    change downU k 𝔫 𝔭 m (heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭) _) = _
    rw [h_eq]; exact downU_heckeU_comm h𝔭 m hh'

lemma downU_of_cuspForms {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) :
    ∀ (m : ℕ) {h : AdelicFn F}, h ∈ CuspForms k (K1 𝔫) →
      downU k 𝔫 𝔭 m h = (heckeU k 𝔫 (primeIdeal0 𝔭) ^ m) h
  | 0, _, _ => rfl
  | m + 1, h, hh => by
    have hstep : ∀ j, heckeU k (𝔫 * primeIdeal0 𝔭 ^ j) (primeIdeal0 𝔭) h =
        heckeU k 𝔫 (primeIdeal0 𝔭) h := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hh' : h ∈ CuspForms k (K1 (𝔫 * primeIdeal0 𝔭 ^ j)) :=
          ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (dvd_mul_right _ _))) hh.1, hh.2⟩
        rw [show 𝔫 * primeIdeal0 𝔭 ^ (j + 1) = (𝔫 * primeIdeal0 𝔭 ^ j) * primeIdeal0 𝔭 by rw [pow_succ, mul_assoc],
          heckeU_eq_of_dvd (dvd_trans h𝔭 (dvd_mul_right _ _)) hh', ih]
    change downU k 𝔫 𝔭 m (heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭) h) = _
    rw [hstep (m + 1), downU_of_cuspForms h𝔭 m (heckeU_mem_CuspForms hh), ← mul_apply_eq_comp, ← pow_succ]

omit [NumberField.IsTotallyReal F] in
lemma diagGL_unif_conj_mem {𝔭 : HeightOneSpectrum (𝓞 F)} {m : ℕ}
    {u : GL (Fin 2) (New.LocField 𝔭)} (hu : u ∈ localPrincipalCong 𝔭 (m + 1)) :
    (TauCeti.diagGL ![New.uniformizer 𝔭, 1])⁻¹ * u * TauCeti.diagGL ![New.uniformizer 𝔭, 1] ∈
      localPrincipalCong 𝔭 m := by
  let d := TauCeti.diagGL ![New.uniformizer 𝔭, 1]
  have hd_inv : d⁻¹ = TauCeti.diagGL ![(New.uniformizer 𝔭)⁻¹, 1] := inv_eq_of_mul_eq_one_left
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two])
  have hbound : ∀ {w : GL (Fin 2) (New.LocField 𝔭)}, w ∈ localPrincipalCong 𝔭 (m + 1) →
      (∀ i j, Valued.v ((d⁻¹ * w * d).1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j) ≤
        WithZero.exp (-(m : ℤ))) ∧ (∀ i j, (d⁻¹ * w * d).1 i j ∈ New.LocInt 𝔭) := by
    intro w hw
    have hw_cong := (mem_localPrincipalCong_iff.mp hw).2.2
    have hval : ∀ i j, Valued.v ((d⁻¹ * w * d).1 i j -
        (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j) ≤ WithZero.exp (-(m : ℤ)) := fun i j ↦ by
      have hle_m : WithZero.exp (-((m + 1 : ℕ) : ℤ)) ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
      fin_cases i <;> fin_cases j
      · change Valued.v ((d⁻¹ * w * d).1 0 0 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 0) ≤ _
        rw [show (d⁻¹ * w * d).1 0 0 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 0 = w.1 0 0 - 1 by
          simp [d, hd_inv, Matrix.mul_apply, Fin.sum_univ_two]; field_simp]
        simpa using (hw_cong 0 0).trans hle_m
      · change Valued.v ((d⁻¹ * w * d).1 0 1 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 1) ≤ _
        rw [show (d⁻¹ * w * d).1 0 1 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 1 =
            ((New.uniformizer 𝔭)⁻¹ : New.LocField 𝔭) * w.1 0 1 by
          simp [d, hd_inv, Matrix.mul_apply, Fin.sum_univ_two]]
        rw [map_mul, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]
        exact (mul_le_mul_of_nonneg_left (by simpa using hw_cong 0 1) zero_le).trans
          (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by dsimp; omega))
      · change Valued.v ((d⁻¹ * w * d).1 1 0 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 1 0) ≤ _
        rw [show (d⁻¹ * w * d).1 1 0 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 1 0 =
            w.1 1 0 * (New.uniformizer 𝔭 : New.LocField 𝔭) by
          simp [d, hd_inv, Matrix.mul_apply, Fin.sum_univ_two]]
        rw [map_mul, New.v_uniformizer]
        exact (mul_le_mul_of_nonneg_right (by simpa using hw_cong 1 0) zero_le).trans
          (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by dsimp; omega))
      · change Valued.v ((d⁻¹ * w * d).1 1 1 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 1 1) ≤ _
        rw [show (d⁻¹ * w * d).1 1 1 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 1 1 = w.1 1 1 - 1 by
          simp [d, hd_inv, Matrix.mul_apply, Fin.sum_univ_two]]
        simpa using (hw_cong 1 1).trans hle_m
    refine ⟨hval, fun i j ↦ ?_⟩
    rw [show (d⁻¹ * w * d).1 i j = ((d⁻¹ * w * d).1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j) +
      (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j by ring]
    exact add_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mpr
      ((hval i j).trans (WithZero.exp_le_exp.mpr (by omega))))
      (by by_cases hij : i = j <;> simp [hij, Matrix.one_apply, one_mem, zero_mem])
  have hinv_eq : (d⁻¹ * u * d)⁻¹ = d⁻¹ * u⁻¹ * d := by group
  exact mem_localPrincipalCong_iff.mpr ⟨(hbound hu).2,
    by simpa [d, hinv_eq] using (hbound ((localPrincipalCong 𝔭 (m + 1)).inv_mem hu)).2, (hbound hu).1⟩


end Lib.HilbertModularForms
