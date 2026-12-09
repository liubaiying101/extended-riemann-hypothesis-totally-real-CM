module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeKernelInv
public import Lib.HilbertGalois.Carayol.CarayolGPrimeUtMat
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceCore

/-!
# Helpers for `G'` Hecke/Bergman–Woods Hole Elliptic Trace Transfer

Provides linear-equivalence trace/nilpotency helpers, split-generator character & eigenvalue
lemmas, `gPrimeScaledCoeff` scale-power propagation, and step factorization of
`gPrimeHeckeSum` for both `gPrimeStepKernelTop` (`isDual = false`) and `gPrimeStepKernelDual`
(`isDual = true`).
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [IsTotallyReal F] [Algebra F New.Ω] in
def indefGPrimeFormsEquivOfEq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w₁ w₂ : QuatWeight F} (hw : w₁ = w₂) (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (K' : Subgroup (carayolSimilAdelic D d)) :
    IndefGPrimeForms D τ₀ hsplit d w₁ χ K' ≃ₗ[ℂ] IndefGPrimeForms D τ₀ hsplit d w₂ χ K' := by
  cases hw; exact LinearEquiv.refl ℂ _

omit [IsTotallyReal F] [Algebra F New.Ω] in
def indefGPrimeFormsEquivOfEqChar {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w₁ w₂ : QuatWeight F} (hw : w₁ = w₂)
    {χ₁ χ₂ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} (hχ : χ₁ = χ₂)
    (K' : Subgroup (carayolSimilAdelic D d)) :
    IndefGPrimeForms D τ₀ hsplit d w₁ χ₁ K' ≃ₗ[ℂ] IndefGPrimeForms D τ₀ hsplit d w₂ χ₂ K' := by
  cases hw; cases hχ; exact LinearEquiv.refl ℂ _

lemma not_isNilpotent_indefGPrimeFormsEquivOfEq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w₁ w₂ : QuatWeight F} (hw : w₁ = w₂) (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (K' : Subgroup (carayolSimilAdelic D d)) {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (h : ι → carayolSimilAdelic D d) (hb : IsHeckeRightBalancedG' K' I a h)
    {f : IndefGPrimeFn D τ₀ d w₁} (hf : f ∈ IndefGPrimeForms D τ₀ hsplit d w₁ χ K')
    (h_not_nil : ∀ N : ℕ, (((gPrimeHeckeSum D τ₀ d w₁ I a h).restrict
      (fun _ hf' ↦ gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit w₁ χ K' I a h hb hf') ^ N) ⟨f, hf⟩) ≠ 0) :
    ¬ IsNilpotent ((gPrimeHeckeSum D τ₀ d w₂ I a h).restrict
      (fun _ hf' ↦ gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit w₂ χ K' I a h hb hf')) := by
  cases hw
  intro ⟨N, hN⟩
  exact h_not_nil N (by rw [hN]; rfl)

lemma trace_pow_eq_of_weight_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w₁ w₂ : QuatWeight F} (hw : w₁ = w₂) (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (K' : Subgroup (carayolSimilAdelic D d)) {ι₁ ι₂ : Type*}
    (I₁ : Finset ι₁) (a₁ : ι₁ → ℂ) (h₁ : ι₁ → carayolSimilAdelic D d)
    (hb₁ : IsHeckeRightBalancedG' K' I₁ a₁ h₁)
    (I₂ : Finset ι₂) (a₂ : ι₂ → ℂ) (h₂ : ι₂ → carayolSimilAdelic D d)
    (hb₂ : IsHeckeRightBalancedG' K' I₂ a₂ h₂) (m : ℕ)
    (hpow : gPrimeHeckeSum D τ₀ d w₂ I₁ a₁ h₁ = gPrimeHeckeSum D τ₀ d w₂ I₂ a₂ h₂ ^ m) :
    LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d w₁ χ K')
        ((gPrimeHeckeSum D τ₀ d w₁ I₁ a₁ h₁).restrict
          (fun _ hf ↦ gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit w₁ χ K' I₁ a₁ h₁ hb₁ hf)) =
      LinearMap.trace ℂ (IndefGPrimeForms D τ₀ hsplit d w₂ χ K')
        ((gPrimeHeckeSum D τ₀ d w₂ I₂ a₂ h₂).restrict
          (fun _ hf ↦ gPrimeHeckeSum_mem_indefGPrimeForms D τ₀ hsplit w₂ χ K' I₂ a₂ h₂ hb₂ hf) ^ m) := by
  cases hw
  congr 1
  ext ⟨f, hf⟩ z g τ'
  rw [restrict_pow_val_gPrime, LinearMap.restrict_apply]
  exact congrFun (congrFun (congrFun (congrArg DFunLike.coe hpow) f) z) g |> fun h ↦ congrFun h τ'

lemma linearEquiv_conj_pow_gPrime {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] (e : E₁ ≃ₗ[ℂ] E₂) (T : Module.End ℂ E₂) (n : ℕ) :
    (e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap) ^ n = e.symm.toLinearMap ∘ₗ (T ^ n) ∘ₗ e.toLinearMap := by
  induction n with
  | zero => ext u; simp
  | succ n ih => ext u; rw [pow_succ', mul_apply_eq_comp, ih]; simp [pow_succ']

lemma nilpotent_conj_iff_gPrime {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] (e : E₁ ≃ₗ[ℂ] E₂) (T : Module.End ℂ E₂) :
    IsNilpotent (e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap) → IsNilpotent T := by
  rintro ⟨N, hN⟩; refine ⟨N, ?_⟩; ext v
  simpa [linearEquiv_conj_pow_gPrime] using congrArg e (congrFun (congrArg DFunLike.coe hN) (e.symm v))

lemma trace_conj_pow_eq_gPrime {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] (e : E₁ ≃ₗ[ℂ] E₂) (T : Module.End ℂ E₂) (m : ℕ) :
    LinearMap.trace ℂ E₁ ((e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap) ^ m) =
      LinearMap.trace ℂ E₂ (T ^ m) := by
  rw [linearEquiv_conj_pow_gPrime]; exact LinearMap.trace_conj' (T ^ m) e.symm

lemma carayolSimilS_scale_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) :
    carayolSimilScaleVal (carayolSimilS w hstar φ_v) = 1 :=
  carayolSimilScaleVal_eq_one (carayolSplitHeckeRaw_mul_star w hstar φ_v _ _)

lemma isHeckeRightBalancedG'_cond {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    {C : Type} [Fintype C] (c_val : ℂ) (fT : C → carayolSimilAdelic D d)
    (fS : carayolSimilAdelic D d) (b : Bool)
    (hT : b = true → IsHeckeRightBalancedG' K' Finset.univ (fun _ ↦ (1 : ℂ)) fT)
    (hS : b = false → IsHeckeRightBalancedG' K' ({()} : Finset Unit) (fun _ ↦ (1 : ℂ)) (fun _ ↦ fS)) :
    IsHeckeRightBalancedG' K' (condCosetFinset (C := C) b)
      (fun (_ : if b = true then C else Unit) ↦ if b then c_val else c_val ^ 2)
      (condCosetElem fT fS b) := by
  cases b
  · intro u hu; obtain ⟨π, hπ⟩ := hS rfl u hu
    exact ⟨π, fun i _ ↦ ⟨Finset.mem_univ (α := Unit) (π i), rfl, (hπ i (Finset.mem_singleton.mpr rfl)).2.2⟩⟩
  · intro u hu; obtain ⟨π, hπ⟩ := hT rfl u hu
    exact ⟨π, fun i _ ↦ ⟨Finset.mem_univ (α := C) (π i), rfl, (hπ i (Finset.mem_univ (α := C) i)).2.2⟩⟩

lemma carayolSimilExtend_mul_cmIncl {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    {c : carayolSimilAdelic D d} {e_c : (New.𝔸f (cmCompositum F d))ˣ}
    (hc : c.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c)
    (z : UpperHalfPlane) (g : carayolSimilAdelic D d) :
    carayolSimilExtend f_D χ z (g * c) = (χ e_c : ℂ) • carayolSimilExtend f_D χ z g := by
  obtain ⟨e_g, q_g, hg⟩ := carayolSimilAdelic_factor_quat_cm g
  have hc' : c.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c *
      carayolQuatInclAdelic D (cmCompositum F d) 1 := by rw [hc, map_one, mul_one]
  rw [carayolSimilExtend_mul_cm_quat hω hχ z g c hg hc', mul_one,
    carayolSimilExtend_apply hω hχ z g hg]

lemma carayolSimilExtend_heckeS_inv_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hunr : ∀ u : (New.LocField (star w))ˣ, Valued.v u.val = 1 → χ (New.locIdele (star w) u) = 1)
    {a_S : ℂ} (haS_ne : a_S ≠ 0)
    (hS : ∀ z g, f_D z (g * D.diagAtPlace (w.below F) φ_v (New.uniformizer (w.below F))
        (New.uniformizer (w.below F))) = a_S • f_D z g)
    (z : UpperHalfPlane) (g : carayolSimilAdelic D d) :
    carayolSimilExtend f_D χ z (g * (carayolSimilS w hstar φ_v)⁻¹) =
      ((((χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹ : ℂˣ) : ℂ) ^ 2 * a_S)⁻¹ •
        carayolSimilExtend f_D χ z g := by
  have hs := carayolSimilExtend_heckeS_eq hω hχ w hstar φ_v hunr hS z (g * (carayolSimilS w hstar φ_v)⁻¹)
  rw [mul_assoc, inv_mul_cancel, mul_one] at hs
  have hμ : ((((χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹ : ℂˣ) : ℂ) ^ 2 * a_S) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (Units.ne_zero _)) haS_ne
  rw [hs, smul_smul, inv_mul_cancel₀ hμ, one_smul]

lemma sum_gPrimeSplitGen {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    {σ : Type} (isDual : Bool) (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (tw : σ → ℂ)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    {τ₀ : InfinitePlace F} {w_base : QuatWeight F} (s : σ) (f : IndefGPrimeFn D τ₀ d w_base) :
    let cs := if isDual then (c_s s)⁻¹ else c_s s
    gPrimeHeckeSum D τ₀ d w_base (gPrimeSplitGenFinset gen s) (gPrimeSplitGenCoeff gen tw s)
      (gPrimeSplitGenElem isDual gen c_s s) f =
      fun z g ↦ if (gen s).isT
        then tw s • ∑ L : CarayolDim1Subspace ((gen s).w.below F),
          f z (g * (cs * (if isDual then (carayolSimilS (gen s).w (gen s).hstar (gen s).φ_v)⁻¹ *
              carayolSimilCosetElem (gen s).w (gen s).hstar (gen s).φ_v L
            else carayolSimilCosetElem (gen s).w (gen s).hstar (gen s).φ_v L)))
        else (tw s) ^ 2 • f z (g * (cs ^ 2 * (if isDual then
            (carayolSimilS (gen s).w (gen s).hstar (gen s).φ_v)⁻¹
          else carayolSimilS (gen s).w (gen s).hstar (gen s).φ_v))) := by
  ext z g τ'; rw [gPrimeHeckeSum_apply]
  dsimp only [gPrimeSplitGenFinset, gPrimeSplitGenCoeff, gPrimeSplitGenElem, SplitGenIdxG']
  cases h : (gen s).isT
  · simp [condCosetFinset, condCosetElem]
  · simp only [condCosetFinset, condCosetElem, ↓reduceIte, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum]
    exact congrArg (tw s * ·)
      (congrArg (Finset.sum · _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _)))

@[instance_reducible]
def gPrimeDecompFintype {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (𝒪 : D.QuatOrder) (K₀ : Subgroup (carayolSimilAdelic D d)) (isDual : Bool)
    (hKo₀ : IsOpen (K₀ : Set (carayolSimilAdelic D d)))
    (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀) :
    Fintype (DecompQuotient (carayolSimilProIwahoriAt w₁ φ₁ K₀) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilUtElem w₁ φ₁ isDual)) :=
  @Fintype.ofFinite _ (finite_decompQuotient_gPrime D 𝒪 d
    (isOpen_carayolSimilProIwahoriAt w₁ φ₁ hKo₀) (carayolGPrimeNeatLevel_of_le inf_le_left hNeat₀) _)

omit [IsTotallyReal F] [Algebra F New.Ω] in
@[instance_reducible]
def gPrimeDim1Fintype (v : New.FinPlace F) : Fintype (CarayolDim1Subspace v) :=
  Fintype.ofFinite _

lemma gPrimeSplitGenSum_eigen_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {K K_D : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w_base : QuatWeight F}
    {χ₀ χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (isDual : Bool) (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (e_c : σ → (New.𝔸f (cmCompositum F d))ˣ)
    (hc_fac : ∀ s, (c_s s).1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (e_c s))
    (tw eig : σ → ℂ) [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    {f_D : IndefQuatFn D τ₀ w_base}
    (hfK : ∀ u ∈ K_D, ∀ z g, f_D z (g * u) = f_D z g)
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (s : σ) (hmax_k : IsMaximalCompactAt D K_D ((gen s).w.below F) (gen s).φ_v)
    (hunr : ∀ u : (New.LocField (star (gen s).w))ˣ, Valued.v u.val = 1 →
      χ (New.locIdele (star (gen s).w) u) = 1)
    {aT_s aS_s : ℂ} (haS_ne : aS_s ≠ 0)
    (hT : indefQuatHeckeT D ((gen s).w.below F) (gen s).φ_v K_D f_D = aT_s • f_D)
    (hS : ∀ z g, f_D z (g * D.diagAtPlace ((gen s).w.below F) (gen s).φ_v
      (New.uniformizer ((gen s).w.below F)) (New.uniformizer ((gen s).w.below F))) = aS_s • f_D z g)
    (heig_s :
      (let lam : ℂ := (((χ (New.locIdele (star (gen s).w) (New.uniformizer (star (gen s).w))))⁻¹ : ℂˣ) : ℂ)
       let ec : ℂ := (χ (if isDual then (e_c s)⁻¹ else e_c s) : ℂ)
       if (gen s).isT then
         if isDual then tw s * ec * ((lam ^ 2 * aS_s)⁻¹ * (lam * aT_s)) else tw s * ec * (lam * aT_s)
       else if isDual then (tw s * ec) ^ 2 * (lam ^ 2 * aS_s)⁻¹ else (tw s * ec) ^ 2 * (lam ^ 2 * aS_s)) = eig s) :
    gPrimeHeckeSum D τ₀ d w_base (gPrimeSplitGenFinset gen s) (gPrimeSplitGenCoeff gen tw s)
      (gPrimeSplitGenElem isDual gen c_s s) (carayolSimilExtend f_D χ) =
      eig s • carayolSimilExtend f_D χ := by
  rw [sum_gPrimeSplitGen isDual gen c_s tw s]
  let w := (gen s).w; let hstar := (gen s).hstar; let φ_v := (gen s).φ_v
  let lam : ℂ := (((χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹ : ℂˣ) : ℂ)
  have hcs_sq_pos : ((c_s s) ^ 2).1 =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom ((e_c s) ^ 2) := by
    rw [Subgroup.coe_pow, hc_fac s, map_pow]
  have hci_fac : ((c_s s)⁻¹).1 =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom ((e_c s)⁻¹) := by
    rw [Subgroup.coe_inv, hc_fac s, map_inv]
  have hcs_sq_inv : (((c_s s)⁻¹) ^ 2).1 =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (((e_c s)⁻¹) ^ 2) := by
    rw [Subgroup.coe_pow, hci_fac, map_pow]
  by_cases ht : (gen s).isT = true
  · simp only [ht, ↓reduceIte]; ext z g τ'
    have hT_raw := carayolSimilExtend_heckeT_eq hfK hω hχ w hstar φ_v hmax_k hunr hT z g
    cases isDual
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcm (L : CarayolDim1Subspace (w.below F)) :
          carayolSimilExtend f_D χ z (g * (c_s s * carayolSimilCosetElem w hstar φ_v L)) =
            (χ (e_c s) : ℂ) • carayolSimilExtend f_D χ z (g * carayolSimilCosetElem w hstar φ_v L) := by
        rw [← mul_assoc, carayolCMIncl_central (hc_fac s), mul_assoc,
          ← carayolCMIncl_central (hc_fac s)]
        exact carayolSimilExtend_mul_cmIncl hω hχ (hc_fac s) z _
      rw [Finset.sum_congr rfl fun L _ ↦ hcm L]
      change (tw s • ∑ L : CarayolDim1Subspace (w.below F),
          ((χ (e_c s) : ℂ) • carayolSimilExtend f_D χ z (g * carayolSimilCosetElem w hstar φ_v L))) τ' = _
      rw [← Finset.smul_sum, congrArg (Finset.sum · _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _)),
        hT_raw, smul_smul, smul_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ht, Bool.false_eq_true, ↓reduceIte] at heig_s ⊢
      rw [← heig_s]
    · simp only [↓reduceIte]
      have hcm (L : CarayolDim1Subspace (w.below F)) :
          carayolSimilExtend f_D χ z (g * ((c_s s)⁻¹ *
              ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L))) =
            (χ (e_c s)⁻¹ : ℂ) • carayolSimilExtend f_D χ z
              (g * ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L)) := by
        rw [← mul_assoc, carayolCMIncl_central hci_fac, mul_assoc, ← carayolCMIncl_central hci_fac]
        exact carayolSimilExtend_mul_cmIncl hω hχ hci_fac z _
      have hSinv (L : CarayolDim1Subspace (w.below F)) :
          carayolSimilExtend f_D χ z (g * ((carayolSimilS w hstar φ_v)⁻¹ *
            carayolSimilCosetElem w hstar φ_v L)) =
            (lam ^ 2 * aS_s)⁻¹ • carayolSimilExtend f_D χ z (g * carayolSimilCosetElem w hstar φ_v L) := by
        rw [← mul_assoc, mul_assoc g, ← carayolSimilS_inv_comm w hstar φ_v, ← mul_assoc]
        have hSinv' : ∀ x, carayolSimilExtend f_D χ z (x * (carayolSimilS w hstar φ_v)⁻¹) =
            (lam ^ 2 * aS_s)⁻¹ • carayolSimilExtend f_D χ z x := fun x ↦
          carayolSimilExtend_heckeS_inv_eq hω hχ w hstar φ_v hunr haS_ne hS z x
        exact hSinv' (g * carayolSimilCosetElem w hstar φ_v L)
      rw [Finset.sum_congr rfl fun L _ ↦ by rw [hcm L, hSinv L]]
      change (tw s • ∑ L : CarayolDim1Subspace (w.below F), ((χ (e_c s)⁻¹ : ℂ) •
          ((lam ^ 2 * aS_s)⁻¹ • carayolSimilExtend f_D χ z (g * carayolSimilCosetElem w hstar φ_v L)))) τ' = _
      rw [← Finset.smul_sum, ← Finset.smul_sum,
        congrArg (Finset.sum · _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _)),
        hT_raw, smul_smul, smul_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ht, ↓reduceIte] at heig_s ⊢
      rw [← heig_s]; dsimp only [lam, w]; ring
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]; ext z g τ'
    cases isDual
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcm : carayolSimilExtend f_D χ z (g * ((c_s s) ^ 2 * carayolSimilS w hstar φ_v)) =
          ((χ (e_c s) : ℂ) ^ 2) • carayolSimilExtend f_D χ z (g * carayolSimilS w hstar φ_v) := by
        rw [← mul_assoc, carayolCMIncl_central hcs_sq_pos, mul_assoc, ← carayolCMIncl_central hcs_sq_pos,
          carayolSimilExtend_mul_cmIncl hω hχ hcs_sq_pos z _, map_pow, Units.val_pow_eq_pow_val]
      have hS_term := carayolSimilExtend_heckeS_eq hω hχ w hstar φ_v hunr hS z g
      change (tw s ^ 2 • carayolSimilExtend f_D χ z _) τ' = _
      rw [hcm, hS_term, smul_smul, smul_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ht, Bool.false_eq_true, ↓reduceIte] at heig_s ⊢
      rw [← heig_s]; dsimp only [lam, w]; ring
    · simp only [↓reduceIte]
      have hcm : carayolSimilExtend f_D χ z (g * (((c_s s)⁻¹) ^ 2 * (carayolSimilS w hstar φ_v)⁻¹)) =
          ((χ (e_c s)⁻¹ : ℂ) ^ 2) • carayolSimilExtend f_D χ z (g * (carayolSimilS w hstar φ_v)⁻¹) := by
        rw [← mul_assoc, carayolCMIncl_central hcs_sq_inv, mul_assoc, ← carayolCMIncl_central hcs_sq_inv,
          carayolSimilExtend_mul_cmIncl hω hχ hcs_sq_inv z _, map_pow, Units.val_pow_eq_pow_val]
      have hS_term := carayolSimilExtend_heckeS_inv_eq hω hχ w hstar φ_v hunr haS_ne hS z g
      change (tw s ^ 2 • carayolSimilExtend f_D χ z _) τ' = _
      rw [hcm, hS_term, smul_smul, smul_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ht, Bool.false_eq_true, ↓reduceIte] at heig_s ⊢
      rw [← heig_s]; dsimp only [lam, w]; ring

section ScaledKernels

def gPrimeScaledCoeff {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ι : Type*} (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) (e : ℤ) (i : ι) : ℂ :=
  a i * ((carayolSimilScaleVal (h i) : ℚ) : ℂ) ^ e

private lemma carayolSimilScaleVal_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
  carayolSimilScaleVal_eq_one <| by
    rw [OneMemClass.coe_one, Units.val_one, one_mul]
    exact QuaternionAlgebra.ext (by simp [carayolStarAdelic]) (by simp [carayolStarAdelic])
      (by simp [carayolStarAdelic]) (by simp [carayolStarAdelic])

lemma gPrimeScaledCoeff_pow {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) (e : ℤ) :
    ∀ (m : ℕ) (p : PowIdxG' ι m),
      (powKernelG' I (gPrimeScaledCoeff a h e) h m).2.1 p =
        gPrimeScaledCoeff (powKernelG' I a h m).2.1 (powKernelG' I a h m).2.2 e p
  | 0, () => by simp [powKernelG', gPrimeScaledCoeff, carayolSimilScaleVal_one]
  | m + 1, (i, p) => by
    have ih := gPrimeScaledCoeff_pow I a h e m p
    dsimp only [powKernelG', gPrimeScaledCoeff] at ih ⊢
    rw [ih, carayolSimilScaleVal_mul, Rat.cast_mul, mul_zpow]; ring

private lemma splitGen_scale_pow_bool {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (isDual : Bool) (w : New.FinPlace (cmCompositum F d))
    (hstar : star w ≠ w) (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (c : carayolSimilAdelic D d) (M_det : ℤ) (b : Bool)
    (i : if b = true then CarayolDim1Subspace (w.below F) else Unit) :
    let e_exp := if isDual then M_det else -M_det
    let tw := ((carayolSimilScaleVal c : ℚ) : ℂ) ^ (-M_det)
    ((carayolSimilScaleVal (condCosetElem (fun L ↦ (if isDual then c⁻¹ else c) *
        (if isDual then (carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L
         else carayolSimilCosetElem w hstar φ_v L))
      ((if isDual then c⁻¹ else c) ^ 2 *
        (if isDual then (carayolSimilS w hstar φ_v)⁻¹ else carayolSimilS w hstar φ_v))
      b i) : ℚ) : ℂ) ^ e_exp = if b then tw else tw ^ 2 := by
  have hs1 : carayolSimilScaleVal (carayolSimilS w hstar φ_v) = 1 := carayolSimilS_scale_one w hstar φ_v
  have ht1 (L : CarayolDim1Subspace (w.below F)) :
      carayolSimilScaleVal (carayolSimilCosetElem w hstar φ_v L) = 1 :=
    carayolSimilScaleVal_splitUnitElem w hstar _
  cases b
  · dsimp only [condCosetElem]
    rw [carayolSimilScaleVal_mul, sq, carayolSimilScaleVal_mul]
    cases isDual
    · simp only [Bool.false_eq_true, ↓reduceIte, hs1, mul_one, Rat.cast_mul, mul_zpow]
      rw [← sq]
    · rw [← sq]
      simp only [↓reduceIte, carayolSimilScaleVal_inv, hs1, inv_one, mul_one,
        Rat.cast_inv, Rat.cast_pow, zpow_neg]
      rw [← zpow_natCast, ← zpow_mul, mul_comm ((2 : ℕ) : ℤ) M_det, zpow_mul, zpow_natCast, inv_zpow]
      simp
  · dsimp only [condCosetElem]
    rw [carayolSimilScaleVal_mul]
    cases isDual
    · simp [ht1 i]
    · simp [carayolSimilScaleVal_mul, carayolSimilScaleVal_inv, hs1, ht1 i, Rat.cast_inv, zpow_neg]

lemma gPrimeWordsKernel_scale_eq {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (isDual : Bool) (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d) (M_det : ℤ)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))] :
    let tw : σ → ℂ := fun s ↦ ((carayolSimilScaleVal (c_s s) : ℚ) : ℂ) ^ (-M_det)
    ∀ (L : List σ) (p : WordIdxG' (SplitGenIdxG' gen) L),
      (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem isDual gen c_s) L).2.1 p *
        ((carayolSimilScaleVal ((wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem isDual gen c_s) L).2.2 p) : ℚ) : ℂ) ^ (if isDual then M_det else -M_det) =
      (wordSumKernelG' (gPrimeSplitGenFinset gen) (gPrimeSplitGenCoeff gen tw)
        (gPrimeSplitGenElem isDual gen c_s) L).2.1 p
  | [], () => by simp [wordSumKernelG', carayolSimilScaleVal_one]
  | s :: L, (i, p) => by
    have ih := gPrimeWordsKernel_scale_eq isDual gen c_s M_det L p
    have hs := splitGen_scale_pow_bool isDual (gen s).w (gen s).hstar (gen s).φ_v (c_s s) M_det
      (gen s).isT i
    dsimp only [wordSumKernelG'] at ih ⊢
    rw [one_mul, carayolSimilScaleVal_mul, Rat.cast_mul, mul_zpow,
      mul_left_comm ((wordSumKernelG' _ _ _ L).2.1 p), ih, gPrimeSplitGenCoeff]
    dsimp only [gPrimeSplitGenElem]; rw [hs]

end ScaledKernels

end Lib.HilbertGalois.Carayol