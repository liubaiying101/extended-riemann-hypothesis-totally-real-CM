module

public import Lib.HilbertModularForms.Silliman.DegreeOne.BdryTensorBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.IntegralLattice
public import Lib.HilbertModularForms.Silliman.DegreeOne.QExpLoc
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatAutCBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatConstTermBridge
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.MemFormsOverChar
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Analytic Bridge for Base-Changed `A_loc` / `B_loc` (`g = 1`)

Connects `R' ⊗[B.RLoc] A_loc k → R' ⊗[B.RLoc] B_loc k` (for any `B.RLoc`-algebra `R'`) to
`formsOverChar ratDefaultPolData (k + 12) 𝔫 R' ψ'` and `C_pkSpace p (k + 12) 𝔫 R'` under
`PrimeToPSquarefreeProp ℚ p 𝔫` and `Ideal.absNorm 𝔫.1 = pe * m`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CongruenceSubgroup Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Matrix.SpecialLinearGroup NumberField TauCeti TauCeti.GlobalNumberFields UpperHalfPlane
open Lib.HilbertGalois.Rational Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Matrix MatrixGroups ModularForm nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section Helpers

private lemma formsOver_map_ringHom {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {q : QExpansion F A}
    (hq : q ∈ formsOver P k (K1 𝔫) A) :
    QExpansion.map f q ∈ formsOver P k (K1 𝔫) B := by
  induction hq using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨x, hx, rfl⟩
    rw [← QExpansion.map_comp,
      show f.comp (Int.castRingHom A) = Int.castRingHom B from RingHom.ext_int _ _]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [← QExpansion.mapSemilinear_apply f, (QExpansion.mapSemilinear f).map_smulₛₗ,
      QExpansion.mapSemilinear_apply]
    exact Submodule.smul_mem _ (f a) hx

private def mfLevelCongr {N₁ N₂ : ℕ} (h : N₁ = N₂) (k : ℤ) :
    _root_.ModularForm ((Gamma1 N₁).map (mapGL ℝ)) k ≃ₗ[ℂ]
      _root_.ModularForm ((Gamma1 N₂).map (mapGL ℝ)) k := by
  subst h; exact LinearEquiv.refl ℂ _

private lemma coe_mfLevelCongr {N₁ N₂ : ℕ} (h : N₁ = N₂) (k : ℤ)
    (F : _root_.ModularForm ((Gamma1 N₁).map (mapGL ℝ)) k) :
    (mfLevelCongr h k F : ℍ → ℂ) = (F : ℍ → ℂ) := by
  subst h; rfl

private lemma mfLevelCongr_diamondOp {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (h : N₁ = N₂) (k : ℤ)
    (a : (ZMod N₁)ˣ) (F : _root_.ModularForm ((Gamma1 N₂).map (mapGL ℝ)) k) :
    TauCeti.diamondOp k a (mfLevelCongr h.symm k F) =
      mfLevelCongr h.symm k
        (TauCeti.diamondOp k (Units.map (ZMod.ringEquivCongr h).toMonoidHom a) F) := by
  subst h
  have ha : Units.map (ZMod.ringEquivCongr (rfl : N₁ = N₁)).toMonoidHom a = a := by ext; simp
  rw [ha]; rfl

private lemma ratFunToAdelic_smul {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} (c : ℂ)
    (F : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) :
    ratFunToAdelic k 𝔫 ⇑(c • F) = c • ratFunToAdelic k 𝔫 F := by
  refine component_injective ratDefaultPolData k 𝔫
    (ratModularFormToAdelic_mem (c • F))
    ((ModularForms k (K1 𝔫)).smul_mem c (ratModularFormToAdelic_mem F)) (funext fun cl ↦ ?_)
  dsimp only
  rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1,
    rat_component_eq_fun_of_default, rat_component_eq_fun_of_default,
    ratComponentToFun_ratFunToAdelic (c • F)]
  funext w
  change c * F (w Rat.infinitePlace) =
    c * ratComponentToFun ratDefaultPolData (ratFunToAdelic k 𝔫 F) (w Rat.infinitePlace)
  rw [ratComponentToFun_ratFunToAdelic F]

end Helpers

section AnalyticBridge

attribute [local instance] trivMulActionFinTwo

variable {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- `R'`-linear `q`-expansion map on `R' ⊗[B.RLoc] A_loc k`. -/
def qExpExt {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ)
    (R' : Type) [CommRing R'] [Algebra B.RLoc R'] :
    (R' ⊗[B.RLoc] ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
      (A_loc B (Or.inl hpe) k)) →ₗ[R'] QExpansion ℚ R' := by
  let w := (2 * ((k / 2) % m_per B pe) + 13) +
    12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))
  have hw_odd : Odd w :=
    ⟨(k / 2) % m_per B pe + 6 + 6 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)), by ring⟩
  have hw13 : 13 ≤ w := by omega
  let qL := secToQExp C hcop_pe hpe hw_odd hw13 (W_half B (Or.inl hpe) k)
  let M := ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (A_loc B (Or.inl hpe) k)
  let toL : (R' ⊗[B.RLoc] M) →ₗ[B.RLoc] QExpansion ℚ R' :=
    TensorProduct.lift (LinearMap.mk₂ B.RLoc
      (fun (r : R') (s : M) ↦ r • QExpansion.map (algebraMap B.RLoc R') (qL s))
      (fun r₁ r₂ s ↦ add_smul r₁ r₂ _)
      (fun c r s ↦ smul_assoc c r _)
      (fun r s₁ s₂ ↦ by
        let t₁ : A_loc B (Or.inl hpe) k := s₁
        let t₂ : A_loc B (Or.inl hpe) k := s₂
        change r • QExpansion.map _ (qL (t₁ + t₂)) = _
        rw [qL.map_add, map_add, smul_add])
      (fun c r s ↦ by
        let t : A_loc B (Or.inl hpe) k := s
        have hq : qL (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)) c • t) = c • qL t :=
          (qL.map_smulₛₗ _ t).trans
            (congrArg (· • qL t) (yMidGlobalSectionsEquiv_baseTopHom B hcop_pe c))
        change r • QExpansion.map (algebraMap B.RLoc R')
            (qL (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)) c • t)) =
          c • (r • QExpansion.map (algebraMap B.RLoc R') (qL t))
        rw [hq, ← QExpansion.mapSemilinear_apply (algebraMap B.RLoc R'),
          (QExpansion.mapSemilinear (algebraMap B.RLoc R')).map_smulₛₗ,
          QExpansion.mapSemilinear_apply, smul_comm, ← algebraMap_smul R' c]))
  exact
    { toFun := toL
      map_add' := toL.map_add
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | tmul r s =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change (c * r) • QExpansion.map (algebraMap B.RLoc R') (qL s) =
            c • (r • QExpansion.map (algebraMap B.RLoc R') (qL s))
          exact mul_smul c r _
        | add x y ihx ihy => rw [smul_add, toL.map_add, toL.map_add, smul_add, ihx, ihy] }

lemma qExpExt_tmul {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ)
    (R' : Type) [CommRing R'] [Algebra B.RLoc R'] (r : R')
    (s : ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (A_loc B (Or.inl hpe) k)) :
    qExpExt C hcop_pe hpe k R' (r ⊗ₜ[B.RLoc] s) =
      r • QExpansion.map (algebraMap B.RLoc R')
        (secToQExp C hcop_pe hpe
          ⟨(k / 2) % m_per B pe + 6 + 6 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)), by ring⟩
          (by omega) (W_half B (Or.inl hpe) k) s) := rfl

lemma qExpExt_mem_formsOver {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {𝔫 : (Ideal (𝓞 ℚ))⁰} (hN : Ideal.absNorm 𝔫.1 = pe * m)
    (k : ℕ) (R' : Type) [CommRing R'] [Algebra B.RLoc R']
    (a' : R' ⊗[B.RLoc] ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
      (A_loc B (Or.inl hpe) k)) :
    qExpExt C hcop_pe hpe k R' a' ∈
      formsOver ratDefaultPolData
        (((2 * ((k / 2) % m_per B pe) + 13) +
          12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)) : ℕ) : ℤ) (K1 𝔫) R' := by
  set w : ℕ := (2 * ((k / 2) % m_per B pe) + 13) +
    12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))
  have hw2 : (2 : ℤ) ≤ (w : ℤ) := by omega
  have hLat := (integralLatticeFull_gOne ℚ (Module.finrank_self ℚ) ratDefaultPolData (w : ℤ) hw2 𝔫).1
  have hsep : ∀ r : B.RLoc, (∀ φ : B.RLoc →+* ℂ, φ r = 0) → r = 0 := fun r hr ↦
    rLocToComplex_injective B ((hr (rLocToComplex B)).trans (map_zero _).symm)
  induction a' using TensorProduct.inductionOn with
  | tmul r s =>
    rw [qExpExt_tmul]
    refine Submodule.smul_mem _ r (formsOver_map_ringHom ratDefaultPolData (w : ℤ) 𝔫
      (algebraMap B.RLoc R') ?_)
    refine formsOver_of_complex_specializations ratDefaultPolData 𝔫 hLat hsep _ fun φ ↦ ?_
    obtain ⟨τ, hτ⟩ := exists_complexAut_rLoc B (rLocToComplex B) φ (rLocToComplex_injective B)
    let t : A_loc B (Or.inl hpe) k := s
    let Fcl := mfLevelCongr hN.symm (w : ℤ) (secToModForm B (W_half B (Or.inl hpe) k) t)
    obtain ⟨fτ, hfτ, hqτ⟩ := rat_exists_autC_modularForm hw2 𝔫 (ratModularFormToAdelic_mem Fcl) τ
    refine (mem_qExpImage_iff _ _ (ModularForms_le_holomorphic (w : ℤ) (K1 𝔫))).mpr ⟨fτ, hfτ, ?_⟩
    have hq_map := (secToQExp_map_complex C hcop_pe hpe
      ⟨(k / 2) % m_per B pe + 6 + 6 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)), by ring⟩
      (by omega) (W_half B (Or.inl hpe) k) t).symm
    calc qExp ratDefaultPolData (w : ℤ) fτ
        = QExpansion.map τ.toRingHom (qExp ratDefaultPolData (w : ℤ) (ratFunToAdelic (w : ℤ) 𝔫 Fcl)) := hqτ
      _ = QExpansion.map τ.toRingHom (powerSeriesToQExp (UpperHalfPlane.qExpansion 1 Fcl)) := by
            rw [← powerSeriesToQExp_qExpansion Fcl]
      _ = QExpansion.map τ.toRingHom (QExpansion.map (rLocToComplex B) _) := by
            rw [coe_mfLevelCongr, hq_map]
      _ = QExpansion.map φ _ := by rw [← QExpansion.map_comp, hτ]
  | add x y ihx ihy =>
    rw [map_add]; exact Submodule.add_mem _ ihx ihy

/-- **Main analytic bridge (`g = 1`):** any `ψZ`-isotypic `a' ∈ R' ⊗[B.RLoc] A_loc k` with
`res' a' = bLocTensorEquiv⁻¹ (v' ∘ sl2zToAdelicGL ∘ rep)` yields a constant-term lift
`G = qExpExt a' ∈ formsOverChar ratDefaultPolData (k + 12) 𝔫 R' ψ'` for `v'`. -/
theorem analytic_lift_of_isotypic_sec {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hpe_pow : ∃ e : ℕ, pe = p ^ e)
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hN : Ideal.absNorm 𝔫.1 = pe * m)
    (hsqf : ConstTerm.PrimeToPSquarefreeProp ℚ p 𝔫)
    {k : ℕ} (hk_odd : k % 2 = 1) (R' : Type) [CommRing R'] [Algebra B.RLoc R']
    (ψ₀' : NarrowRayClassGroup (pPartIdeal p 𝔫) →* R'ˣ)
    {v' : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] → R'}
    (hv' : v' ∈ C_pkSpace p ((k + 12 : ℕ) : ℤ) 𝔫 R')
    (a' : R' ⊗[B.RLoc] ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
      (A_loc B (Or.inl hpe) k))
    (ha'_iso : ∀ a : (ZMod (pe * m))ˣ,
      (resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
        (ρA_loc B (Or.inl hpe) k a)).baseChange R' a' =
      (ψ₀' (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)
        ((ratNarrowRayEquivZModOfEq 𝔫 hN).symm a)) : R') • a')
    (ha'_res : (resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
        (res_loc C hcop_pe hpe k)).baseChange R' a' =
      (bLocTensorEquiv C hcop_pe k R').symm (fun z ↦ v' (sl2zToAdelicGL z.rep))) :
    qExpExt C hcop_pe hpe k R' a' ∈
        formsOverChar ratDefaultPolData ((k + 12 : ℕ) : ℤ) 𝔫 R'
          (ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) ∧
      ∀ (φ' : R' →+* ℂ) (f : AdelicFn ℚ),
        f ∈ ModularFormsChar ((k + 12 : ℕ) : ℤ) 𝔫
          ((Units.map φ'.toMonoidHom).comp
            (ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)))) →
        qExp ratDefaultPolData ((k + 12 : ℕ) : ℤ) f =
          QExpansion.map φ' (qExpExt C hcop_pe hpe k R' a') →
        constTermMap ratDefaultPolData p ((k + 12 : ℕ) : ℤ) 𝔫 f = φ' ∘ v' := by
  have hw_eq : (2 * ((k / 2) % m_per B pe) + 13) +
      12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)) = k + 12 :=
    weight_half_eq_add_twelve B hk_odd
  set w : ℕ := (2 * ((k / 2) % m_per B pe) + 13) +
    12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))
  have hw2 : (2 : ℤ) ≤ (w : ℤ) := by omega
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  rw [← hw_eq] at hv' ⊢
  let mfOf : A_loc B (Or.inl hpe) k →+
      _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) (w : ℤ) :=
    (mfLevelCongr hN.symm (w : ℤ)).toAddMonoidHom.comp
      (secToModForm B (W_half B (Or.inl hpe) k))
  let ψ' := ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
  have hcanon : ∀ φ'_c : R' →+* ℂ, φ'_c.comp (algebraMap B.RLoc R') = rLocToComplex B →
      ∃ f₀ ∈ ModularFormsChar (w : ℤ) 𝔫 ((Units.map φ'_c.toMonoidHom).comp ψ'),
        qExp ratDefaultPolData (w : ℤ) f₀ = QExpansion.map φ'_c (qExpExt C hcop_pe hpe k R' a') ∧
        constTermMap ratDefaultPolData p (w : ℤ) 𝔫 f₀ = φ'_c ∘ v' := by
    intro φ'_c hφ'_c
    let M := ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (A_loc B (Or.inl hpe) k)
    let specMF : (R' ⊗[B.RLoc] M) →+
        _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) (w : ℤ) :=
      TensorProduct.liftAddHom
        { toFun := fun (r : R') ↦
            { toFun := fun (s : M) ↦ φ'_c r • mfOf s
              map_zero' := by
                change φ'_c r • mfOf (0 : A_loc B (Or.inl hpe) k) = 0
                rw [mfOf.map_zero, smul_zero]
              map_add' := fun s₁ s₂ ↦ by
                let t₁ : A_loc B (Or.inl hpe) k := s₁
                let t₂ : A_loc B (Or.inl hpe) k := s₂
                change φ'_c r • mfOf (t₁ + t₂) = φ'_c r • mfOf t₁ + φ'_c r • mfOf t₂
                rw [mfOf.map_add, smul_add] }
          map_zero' := by ext s; simp
          map_add' := fun r₁ r₂ ↦ by ext s; simp [add_smul] }
        (fun c r s ↦ by
          let t : A_loc B (Or.inl hpe) k := s
          change φ'_c (c • r) • mfOf t =
            φ'_c r • mfOf (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)) c • t)
          have hms : mfOf (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)) c • t) =
              rLocToComplex B c • mfOf t := by
            change mfLevelCongr hN.symm (w : ℤ) (secToModForm B _ _) = _
            rw [secToModForm_smul B hcop_pe, yMidGlobalSectionsEquiv_baseTopHom B hcop_pe c,
              map_smul]; rfl
          have hc : φ'_c (algebraMap B.RLoc R' c) = rLocToComplex B c := RingHom.congr_fun hφ'_c c
          rw [hms, Algebra.smul_def, map_mul, hc, smul_smul, mul_comm])
    have hspec_smul : ∀ (c : R') (x : R' ⊗[B.RLoc] M), specMF (c • x) = φ'_c c • specMF x :=
      fun c x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul r s =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change φ'_c (c * r) • mfOf s = φ'_c c • (φ'_c r • mfOf s)
          rw [map_mul, mul_smul]
        | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
    have hspec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : R' ⊗[B.RLoc] M),
        TauCeti.diamondOp (w : ℤ) (ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞))
            (specMF x) =
          specMF ((resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
            (ρA_loc B (Or.inl hpe) k
              (ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞)))).baseChange R'
            x) := fun 𝔞 x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul r s =>
        let t : A_loc B (Or.inl hpe) k := s
        rw [LinearMap.baseChange_tmul]
        change TauCeti.diamondOp (w : ℤ) _ (φ'_c r • mfOf t) = φ'_c r • mfOf _
        rw [map_smul]
        congr 1
        change TauCeti.diamondOp (w : ℤ) _ (mfLevelCongr hN.symm (w : ℤ) (secToModForm B _ t)) =
          mfLevelCongr hN.symm (w : ℤ) (secToModForm B _ ((ρℰ₀ B _ _).asHom.app ⊤ t))
        rw [mfLevelCongr_diamondOp hN, secToModForm_diamond B (W_half B (Or.inl hpe) k) _ t]; rfl
      | add x y ihx ihy => simp only [map_add, ihx, ihy]
    have hspec_q : ∀ x : R' ⊗[B.RLoc] M,
        powerSeriesToQExp (UpperHalfPlane.qExpansion 1 (specMF x)) =
          QExpansion.map φ'_c (qExpExt C hcop_pe hpe k R' x) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul r s =>
        let t : A_loc B (Or.inl hpe) k := s
        rw [qExpExt_tmul]
        change powerSeriesToQExp (UpperHalfPlane.qExpansion 1 (φ'_c r • mfOf t :
            _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) (w : ℤ))) = _
        rw [FunLike.coe_smul,
          _root_.ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _),
          map_smul, ← QExpansion.mapSemilinear_apply φ'_c,
          (QExpansion.mapSemilinear φ'_c).map_smulₛₗ, QExpansion.mapSemilinear_apply,
          ← QExpansion.map_comp, hφ'_c]
        congr 1
        exact (congrArg (fun f ↦ powerSeriesToQExp (UpperHalfPlane.qExpansion 1 f))
          (coe_mfLevelCongr hN.symm (w : ℤ) (secToModForm B (W_half B (Or.inl hpe) k) t))).trans
          (secToQExp_map_complex C hcop_pe hpe _ _ (W_half B (Or.inl hpe) k) t).symm
      | add x y ihx ihy =>
        rw [map_add, FunLike.coe_add,
          _root_.ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map _),
          map_add, map_add, map_add, ihx, ihy]
    have hspec_ct : ∀ (z : Gamma1CuspsUnram pe m) (x : R' ⊗[B.RLoc] M),
        Tendsto ((specMF x : ℍ → ℂ) ∣[(w : ℤ)] z.rep) UpperHalfPlane.atImInfty
          (𝓝 (φ'_c (bLocTensorEquiv C hcop_pe k R'
            ((resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
              (res_loc C hcop_pe hpe k)).baseChange R' x) z))) := fun z x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul r s =>
        let t : A_loc B (Or.inl hpe) k := s
        rw [LinearMap.baseChange_tmul, bLocTensorEquiv_tmul, map_mul]
        change Tendsto (((φ'_c r • mfOf t :
            _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) (w : ℤ)) : ℍ → ℂ) ∣[
            (w : ℤ)] z.rep) _
          (𝓝 (φ'_c r * φ'_c (algebraMap B.RLoc R' (res_loc C hcop_pe hpe k t z))))
        have hcoe : (mfOf t : ℍ → ℂ) = (secToModForm B (W_half B (Or.inl hpe) k) t : ℍ → ℂ) :=
          coe_mfLevelCongr hN.symm (w : ℤ) _
        rw [show φ'_c (algebraMap B.RLoc R' (res_loc C hcop_pe hpe k t z)) =
              rLocToComplex B (res_loc C hcop_pe hpe k t z) from RingHom.congr_fun hφ'_c _,
          FunLike.coe_smul, hcoe,
          show (φ'_c r • (secToModForm B (W_half B (Or.inl hpe) k) t : ℍ → ℂ)) ∣[(w : ℤ)] z.rep =
              φ'_c r • ((secToModForm B (W_half B (Or.inl hpe) k) t : ℍ → ℂ) ∣[(w : ℤ)] z.rep) from
            funext fun τ ↦ by simp [_root_.ModularForm.SL_slash_apply, mul_assoc]]
        exact (secToModForm_res_loc_tendsto C hcop_pe hpe k t z).const_smul (φ'_c r)
      | add x y ihx ihy =>
        rw [map_add, FunLike.coe_add, SlashAction.add_slash,
          map_add, map_add, Pi.add_apply, map_add]
        exact ihx.add ihy
    refine ⟨ratFunToAdelic (w : ℤ) 𝔫 (specMF a'), ⟨ratModularFormToAdelic_mem _, ?_⟩, ?_, ?_⟩
    · refine (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, rat_diamond_ratFunToAdelic 𝔞 (specMF a'), hspec_dia 𝔞 a', ha'_iso,
        MulEquiv.symm_apply_apply, hspec_smul, ratFunToAdelic_smul]
      rfl
    · rw [← powerSeriesToQExp_qExpansion (specMF a'), hspec_q a']
    · refine C_pkSpace_ext_sl2zToAdelicGL hpe_pow hcop hN
        (constTermMap_mem_C_pkSpace ratDefaultPolData p (ratModularFormToAdelic_mem _))
        (C_pkSpace_map φ'_c hv') fun z ↦ ?_
      have hz_unr : mkAdelicCusp 𝔫 (sl2zToAdelicGL z.rep) ∈ CuspPUnram p 𝔫 :=
        (mkAdelicCusp_sl2zToAdelicGL_mem_CuspPUnram_iff hpe_pow hcop hN z.rep).mpr z.hrep
      have ht := hspec_ct z a'
      rw [ha'_res, LinearEquiv.apply_symm_apply] at ht
      exact rat_constTermMap_ratFunToAdelic_sl2z_of_tendsto (specMF a') z.rep hz_unr ht
  refine ⟨?_, fun φ' f hf hqf ↦
    rat_autC_transport_hconstSec B hsqf hw2 (algebraMap B.RLoc R') (rLocToComplex B)
      (rLocToComplex_injective B) ψ₀' (qExpExt C hcop_pe hpe k R' a') v' hcanon φ' hf.1 hqf⟩
  rw [mem_formsOverChar_iff]
  refine ⟨qExpExt_mem_formsOver C hcop_pe hpe hN k R' a', fun φ' ↦ ?_⟩
  obtain ⟨f, hf, hqf, _⟩ := rat_autC_transport_spec B hsqf hw2 (algebraMap B.RLoc R')
    (rLocToComplex B) (rLocToComplex_injective B) ψ₀' (qExpExt C hcop_pe hpe k R' a') v' hcanon φ'
  exact (mem_qExpImage_iff _ _
    ((ModularFormsChar_le (w : ℤ) 𝔫 _).trans (ModularForms_le_holomorphic (w : ℤ) (K1 𝔫)))).mpr
    ⟨f, hf, hqf⟩

end AnalyticBridge

end Lib.HilbertModularForms.Silliman.DegreeOne
