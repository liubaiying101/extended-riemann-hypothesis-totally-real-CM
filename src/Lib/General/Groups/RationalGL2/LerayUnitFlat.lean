module

public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.LerayAlgShear
import Lib.General.Groups.RationalGL2.CharCechModel
import Lib.General.Groups.RationalGL2.KempfVanishingCore
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Frobenius unit isomorphism `V ≅ Ind_B^{GL₂}(V|_B)` for flat `V`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

private lemma trunc_invert_like_toLaurent (f : LaurentPolynomial R →ₐ[R] LaurentPolynomial R)
    (hfC : ∀ r : R, f (LaurentPolynomial.C r) = LaurentPolynomial.C r)
    (hfT : ∀ n : ℤ, f (LaurentPolynomial.T n) = LaurentPolynomial.T (-n)) (q : Polynomial R) :
    LaurentPolynomial.trunc (f (Polynomial.toLaurent q)) = Polynomial.C (q.coeff 0) := by
  refine Polynomial.induction_on' q (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun n r ↦ ?_)
  · rw [map_add, map_add, map_add, hp₁, hp₂, Polynomial.coeff_add, map_add]
  · rw [Polynomial.toLaurent_C_mul_T, map_mul, hfC, hfT]
    cases n with
    | zero =>
      rw [Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, mul_one,
        ← mul_one (LaurentPolynomial.C r), ← LaurentPolynomial.T_zero,
        LaurentPolynomial.trunc_C_mul_T]
      simp
    | succ k =>
      rw [LaurentPolynomial.trunc_C_mul_T]
      split_ifs with hk
      · omega
      · simp

private noncomputable def charCechKerEquiv :
    LinearMap.ker (charCechModel R 0 0) ≃ₗ[R] R :=
  let fwd : LinearMap.ker (charCechModel R 0 0) →ₗ[R] R :=
    { toFun x := x.1.1.coeff 0
      map_add' x y := Polynomial.coeff_add x.1.1 y.1.1 0
      map_smul' r x := by
        change (r • x.1.1).coeff 0 = r * x.1.1.coeff 0
        rw [AddMonoidAlgebra.coeff_smul_apply]; rfl }
  let bwd : R →ₗ[R] LinearMap.ker (charCechModel R 0 0) :=
    { toFun r := ⟨(Polynomial.C r, Polynomial.C r), by
        rw [LinearMap.mem_ker, charCechModel_apply]; simp⟩
      map_add' r s := Subtype.ext (Prod.ext Polynomial.C_add Polynomial.C_add)
      map_smul' r s := Subtype.ext (Prod.ext (by simp) (by simp)) }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun r ↦ by dsimp [fwd, bwd]; simp)
    (LinearMap.ext fun ⟨⟨p, q⟩, hx⟩ ↦ Subtype.ext <| by
      rw [LinearMap.mem_ker, charCechModel_apply] at hx
      simp only [Int.natAbs_zero, pow_zero, sub_self, LaurentPolynomial.T_zero, one_smul, one_mul,
        sub_eq_zero] at hx
      have hp : p = Polynomial.C (q.coeff 0) := by
        have ht := congrArg LaurentPolynomial.trunc hx
        rw [Polynomial.trunc_toLaurent] at ht
        exact ht.trans (trunc_invert_like_toLaurent R LaurentPolynomial.invert.toAlgHom
          (fun _ ↦ by simp) (fun _ ↦ by simp) q)
      have hinv : Polynomial.toLaurent q = LaurentPolynomial.invert.symm (Polynomial.toLaurent p) := by
        rw [hx, AlgEquiv.symm_apply_apply]
      have hq : q = Polynomial.C (p.coeff 0) := by
        have ht := congrArg LaurentPolynomial.trunc hinv
        rw [Polynomial.trunc_toLaurent] at ht
        exact ht.trans (trunc_invert_like_toLaurent R LaurentPolynomial.invert.symm.toAlgHom
          (fun r ↦ (AlgEquiv.symm_apply_eq _).mpr (by simp))
          (fun n ↦ (AlgEquiv.symm_apply_eq _).mpr (by simp)) p)
      have hcoeff : q.coeff 0 = p.coeff 0 := by rw [hp, Polynomial.coeff_C_zero]
      exact Prod.ext (hp.trans (congrArg Polynomial.C hcoeff)).symm hq.symm)

private lemma mem_induced_trivial_iff (g : OGL2 R) :
    ((1 : R) : charModule R 0 0) ⊗ₜ[R] g ∈
        TauCeti.Comodule.induced (gl2ToB R).hom.toCoalgHom (charModule R 0 0) ↔
      (1 : OB R) ⊗ₜ[R] g = gl2LeftBCoact R g := by
  let one : charModule R 0 0 := (1 : R)
  change one ⊗ₜ[R] g ∈ _ ↔ _
  rw [TauCeti.Comodule.mem_induced_iff]
  have hco : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R 0 0) one =
      one ⊗ₜ[R] (1 : OB R) :=
    (TauCeti.Comodule.groupLike_coact_apply (R := R) (C := OB R) (weightChar R 0 0) (1 : R)).trans
      (by rw [weightChar_zero, GroupLike.val_one]; rfl)
  have hlhs : (TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R 0 0)).rTensor
        (OGL2 R) (one ⊗ₜ[R] g) = one ⊗ₜ[R] (1 : OB R) ⊗ₜ[R] g := by
    rw [LinearMap.rTensor_tmul, hco]
  have hrhs : (TensorProduct.assoc R (charModule R 0 0) (OB R) (OGL2 R)).symm
        ((((gl2ToB R).hom.toCoalgHom : OGL2 R →ₗ[R] OB R).rTensor (OGL2 R) ∘ₗ
          Coalgebra.comul).lTensor (charModule R 0 0) (one ⊗ₜ[R] g)) =
      (TensorProduct.assoc R (charModule R 0 0) (OB R) (OGL2 R)).symm
        (one ⊗ₜ[R] gl2LeftBCoact R g) := by
    rw [LinearMap.lTensor_tmul, LinearMap.comp_apply]; rfl
  rw [hlhs, hrhs]
  let lid2 : ((charModule R 0 0 : Type u) ⊗[R] (OB R ⊗[R] OGL2 R)) ≃ₗ[R]
      (OB R ⊗[R] OGL2 R) := TensorProduct.lid R (OB R ⊗[R] OGL2 R)
  constructor
  · intro h
    have h1 := congrArg (TensorProduct.assoc R (charModule R 0 0) (OB R) (OGL2 R)) h
    rw [(TensorProduct.assoc R (charModule R 0 0) (OB R) (OGL2 R)).apply_symm_apply,
      TensorProduct.assoc_tmul] at h1
    have h2 := congrArg lid2 h1
    change (1 : R) • ((1 : OB R) ⊗ₜ[R] g) = (1 : R) • gl2LeftBCoact R g at h2
    simpa only [one_smul] using h2
  · intro h; rw [← h, TensorProduct.assoc_symm_tmul]

private lemma exact_algebraMap_sub_gl2LeftBCoact :
    let ι := Algebra.linearMap R (OGL2 R)
    let ψ := TensorProduct.mk R (OB R) (OGL2 R) (1 : OB R) - (gl2LeftBCoact R).toLinearMap
    Function.Injective ι ∧ Function.Exact ι ψ := by
  intro ι ψ
  have hinj : Function.Injective ι := fun r₁ r₂ h ↦ by
    have hc := congrArg (Coalgebra.counit (R := R) (A := OGL2 R)) h
    simpa [ι, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using hc
  have hcomp : ∀ r : R, ψ (ι r) = 0 := fun r ↦ by
    simp only [ψ, ι, LinearMap.sub_apply, TensorProduct.mk_apply, AlgHom.toLinearMap_apply,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rw [Algebra.TensorProduct.one_def, sub_self, smul_zero]
  let K := LinearMap.ker ψ
  let one : charModule R 0 0 := (1 : R)
  let lid : ((charModule R 0 0 : Type u) ⊗[R] OGL2 R) ≃ₗ[R] OGL2 R := TensorProduct.lid R (OGL2 R)
  let eK0 : K ≃ₗ[R] ((indBToGL2 R).obj (charModule R 0 0) : Type u) :=
    { toFun x := ⟨one ⊗ₜ[R] x.1, (mem_induced_trivial_iff R x.1).mpr
        (sub_eq_zero.mp (LinearMap.mem_ker.mp x.2))⟩
      invFun t := ⟨lid t.1, by
        rw [LinearMap.mem_ker]; dsimp only [ψ]; rw [LinearMap.sub_apply, sub_eq_zero]
        have ht : ((1 : R) : charModule R 0 0) ⊗ₜ[R] lid t.1 = t.1 := lid.symm_apply_apply t.1
        refine (mem_induced_trivial_iff R (lid t.1)).mp ?_; rw [ht]; exact t.2⟩
      map_add' _ _ := Subtype.ext (TensorProduct.tmul_add _ _ _)
      map_smul' r x := Subtype.ext (TensorProduct.tmul_smul r one x.1)
      left_inv x := Subtype.ext (by change TensorProduct.lid R (OGL2 R) ((1 : R) ⊗ₜ[R] x.1) = x.1; simp)
      right_inv t := Subtype.ext (lid.symm_apply_apply t.1) }
  obtain ⟨e₀, e₁, he⟩ := cechDiff_char_equiv_model R 0 0
  let eK2 : LinearMap.ker (cechDiff R (charModule R 0 0)) ≃ₗ[R]
      LinearMap.ker (charCechModel R 0 0) :=
    LinearEquiv.ofBijective
      ((e₀.toLinearMap).restrict fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        have h1 := LinearMap.congr_fun he x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
        rw [hx, map_zero] at h1; exact h1.symm)
      ⟨fun _ _ h ↦ Subtype.ext (e₀.injective (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ ↦ ⟨⟨e₀.symm y, by
        rw [LinearMap.mem_ker] at hy ⊢
        have h1 := LinearMap.congr_fun he (e₀.symm y)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e₀.apply_symm_apply] at h1
        exact e₁.injective (h1.trans (hy.trans (map_zero e₁).symm))⟩,
        Subtype.ext (e₀.apply_symm_apply y)⟩⟩
  let eK : K ≃ₗ[R] R :=
    eK0.trans ((indBToGL2_equiv_cechKer R (charModule R 0 0)).some.trans
      (eK2.trans (charCechKerEquiv R)))
  let ιK : R →ₗ[R] K := LinearMap.codRestrict K ι fun r ↦ LinearMap.mem_ker.mpr (hcomp r)
  let εK : K →ₗ[R] R := (Coalgebra.counit (R := R) (A := OGL2 R)).comp (Submodule.subtype K)
  have hε1 : εK (ιK 1) = 1 := by
    simp [εK, ιK, ι, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  refine ⟨hinj, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ hcomp r⟩⟩
  let k : K := ⟨x, LinearMap.mem_ker.mpr hx⟩
  let gen : K := eK.symm 1
  have hgen (y : K) : y = eK y • gen := eK.injective (by simp [gen])
  have h1 : εK (ιK 1) = eK (ιK 1) * εK gen := by
    conv_lhs => rw [hgen (ιK 1), map_smul, smul_eq_mul]
  rw [hε1] at h1
  let z : K := gen - εK gen • ιK 1
  have hεz : εK z = 0 := by simp [z, hε1]
  have hez : eK z = 0 := by
    have hz1 : εK z = eK z * εK gen := by conv_lhs => rw [hgen z, map_smul, smul_eq_mul]
    rw [hεz] at hz1
    have hz2 := congrArg (· * eK (ιK 1)) hz1
    rw [zero_mul, mul_assoc, mul_comm (εK gen), ← h1, mul_one] at hz2
    exact hz2.symm
  have hgen_eq : gen = εK gen • ιK 1 := sub_eq_zero.mp (show z = 0 by rw [hgen z, hez, zero_smul])
  refine ⟨eK k * εK gen, ?_⟩
  have hk : k = ιK (eK k * εK gen) := by
    calc k = eK k • gen := hgen k
      _ = eK k • (εK gen • ιK 1) := by conv_lhs => rw [hgen_eq]
      _ = (eK k * εK gen) • ιK 1 := smul_smul _ _ _
      _ = ιK (eK k * εK gen) := by simpa [smul_eq_mul] using (map_smul ιK (eK k * εK gen) 1).symm
  exact congrArg Subtype.val hk.symm

private lemma algShear_id_comp_antipode {V : GL2Mod R} {A : Type u} [Ring A] [Algebra R A]
    (α : OGL2 R →ₐ[R] A) :
    algShear R (V := V) α LinearMap.id ∘ₗ algShear R (V := V) α (HopfAlgebra.antipode R) =
      LinearMap.id := by
  rw [algShear_comp, ← LinearMap.lTensor_def, HopfAlgebra.mul_antipode_lTensor_comul,
    algShear_counit]

private lemma algShear_antipode_comp_id {V : GL2Mod R} {A : Type u} [Ring A] [Algebra R A]
    (α : OGL2 R →ₐ[R] A) :
    algShear R (V := V) α (HopfAlgebra.antipode R) ∘ₗ algShear R (V := V) α LinearMap.id =
      LinearMap.id := by
  rw [algShear_comp, ← LinearMap.rTensor_def, HopfAlgebra.mul_antipode_rTensor_comul,
    algShear_counit]

private lemma algShear_id_tmul_one (V : GL2Mod R) (v : V) :
    algShear R (V := V) (AlgHom.id R (OGL2 R)) LinearMap.id (v ⊗ₜ[R] (1 : OGL2 R)) =
      TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v := by
  rw [algShear_tmul]
  have hmap : (LinearMap.mul R (OGL2 R)).flip (1 : OGL2 R) ∘ₗ
      (AlgHom.id R (OGL2 R)).toLinearMap ∘ₗ LinearMap.id = LinearMap.id := by
    ext x; simp
  rw [hmap, LinearMap.lTensor_id, LinearMap.id_apply]

private lemma coactB_rTensor_lTensor_mul (V : GL2Mod R) (g : OGL2 R) (w : V ⊗[R] OGL2 R) :
    (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R)
        ((((LinearMap.mul R (OGL2 R)).flip g).lTensor V) w) =
      (((LinearMap.mul R (OGL2 R)).flip g).lTensor (V ⊗[R] OB R))
        (((gl2ToB R).hom.toLinearMap.lTensor V).rTensor (OGL2 R)
          ((TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V)).rTensor (OGL2 R) w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul v' c =>
    change (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)) v' ⊗ₜ[R]
        (c * g) =
      ((gl2ToB R).hom.toLinearMap.lTensor V)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v') ⊗ₜ[R] (c * g)
    exact congrArg (· ⊗ₜ[R] (c * g))
      (TauCeti.Comodule.corestrict_coact_apply (gl2ToB R).hom.toCoalgHom v')
  | add x y hx hy =>
    have hadd : ∀ a b : V ⊗[R] OGL2 R,
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R)
          (a + b) =
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R) a +
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R) b :=
      fun a b ↦ map_add _ a b
    rw [LinearMap.map_add, hadd, hx, hy, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add]
    rfl

private lemma assoc_coactB_algShear_apply (V : GL2Mod R) (x : V ⊗[R] OGL2 R) :
    (TensorProduct.assoc R ((resB R).obj V) (OB R) (OGL2 R))
        ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R)
          (algShear R (V := V) (AlgHom.id R (OGL2 R)) LinearMap.id x)) =
      algShear R (V := V) (gl2LeftBCoact R) LinearMap.id
        ((TensorProduct.mk R (OB R) (OGL2 R) (1 : OB R)).lTensor V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v g =>
    have hassoc : (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V)).rTensor (OGL2 R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v) =
        (TensorProduct.assoc R V (OGL2 R) (OGL2 R)).symm
          (Coalgebra.comul.lTensor V
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v)) :=
      (TensorProduct.assoc R V (OGL2 R) (OGL2 R)).eq_symm_apply.mpr
        (LinearMap.congr_fun (TauCeti.Comodule.coact_coassoc (R := R) (C := OGL2 R) (M := V)) v)
    rw [algShear_tmul, LinearMap.lTensor_tmul, TensorProduct.mk_apply, algShear_tmul]
    have h1 : (((LinearMap.mul R (OGL2 R)).flip g ∘ₗ (AlgHom.id R (OGL2 R)).toLinearMap ∘ₗ
          LinearMap.id).lTensor V) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v) =
        (((LinearMap.mul R (OGL2 R)).flip g).lTensor V)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v) := rfl
    rw [h1, coactB_rTensor_lTensor_mul, hassoc]
    let L : V ⊗[R] OGL2 R →ₗ[R] V ⊗[R] (OB R ⊗[R] OGL2 R) :=
      (TensorProduct.assoc R V (OB R) (OGL2 R)).toLinearMap ∘ₗ
        (((LinearMap.mul R (OGL2 R)).flip g).lTensor (V ⊗[R] OB R)) ∘ₗ
        ((gl2ToB R).hom.toLinearMap.lTensor V).rTensor (OGL2 R) ∘ₗ
        (TensorProduct.assoc R V (OGL2 R) (OGL2 R)).symm.toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := OGL2 R)).lTensor V
    let R_map : V ⊗[R] OGL2 R →ₗ[R] V ⊗[R] (OB R ⊗[R] OGL2 R) :=
      ((LinearMap.mul R (OB R ⊗[R] OGL2 R)).flip ((1 : OB R) ⊗ₜ[R] g) ∘ₗ
        (gl2LeftBCoact R).toLinearMap ∘ₗ LinearMap.id).lTensor V
    have hLR : L = R_map := TensorProduct.ext' fun v' c ↦ by
      let A1 : OGL2 R ⊗[R] OGL2 R →ₗ[R] OB R ⊗[R] OGL2 R :=
        ((LinearMap.mul R (OGL2 R)).flip g).lTensor (OB R) ∘ₗ
          (gl2ToB R).hom.toLinearMap.rTensor (OGL2 R)
      let A2 : OGL2 R ⊗[R] OGL2 R →ₗ[R] OB R ⊗[R] OGL2 R :=
        (LinearMap.mul R (OB R ⊗[R] OGL2 R)).flip ((1 : OB R) ⊗ₜ[R] g) ∘ₗ
          (gl2ToB R).hom.toLinearMap.rTensor (OGL2 R)
      have hA : A1 = A2 := TensorProduct.ext' fun c₁ c₂ ↦ by
        simp [A1, A2, Algebra.TensorProduct.tmul_mul_tmul]
      have hM : (TensorProduct.assoc R V (OB R) (OGL2 R)).toLinearMap ∘ₗ
            (((LinearMap.mul R (OGL2 R)).flip g).lTensor (V ⊗[R] OB R)) ∘ₗ
            ((gl2ToB R).hom.toLinearMap.lTensor V).rTensor (OGL2 R) ∘ₗ
            (TensorProduct.assoc R V (OGL2 R) (OGL2 R)).symm.toLinearMap ∘ₗ
            TensorProduct.mk R V (OGL2 R ⊗[R] OGL2 R) v' =
          TensorProduct.mk R V (OB R ⊗[R] OGL2 R) v' ∘ₗ A1 :=
        TensorProduct.ext' fun c₁ c₂ ↦ by simp [A1]
      have hL_tmul : L (v' ⊗ₜ[R] c) = v' ⊗ₜ[R] A1 (Coalgebra.comul (R := R) c) :=
        LinearMap.congr_fun hM (Coalgebra.comul (R := R) c)
      rw [hL_tmul, show R_map (v' ⊗ₜ[R] c) = v' ⊗ₜ[R] A2 (Coalgebra.comul (R := R) c) from rfl, hA]
    exact LinearMap.congr_fun hLR (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v)
  | add x y hx hy =>
    have hadd_coB : ∀ a b : V ⊗[R] OGL2 R,
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R)
          (a + b) =
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R) a +
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R) b :=
      fun a b ↦ map_add _ a b
    have hadd_assoc : ∀ a b : ((resB R).obj V ⊗[R] OB R) ⊗[R] OGL2 R,
        (TensorProduct.assoc R ((resB R).obj V) (OB R) (OGL2 R)) (a + b) =
        (TensorProduct.assoc R ((resB R).obj V) (OB R) (OGL2 R)) a +
        (TensorProduct.assoc R ((resB R).obj V) (OB R) (OGL2 R)) b :=
      fun a b ↦ map_add _ a b
    rw [LinearMap.map_add, hadd_coB, hadd_assoc, hx, hy, LinearMap.map_add, LinearMap.map_add]
    rfl

private lemma gl2LeftBCoact_comp_algShear (V : GL2Mod R) :
    (gl2LeftBCoact R).toLinearMap.lTensor V ∘ₗ
        algShear R (V := V) (AlgHom.id R (OGL2 R)) LinearMap.id =
      algShear R (V := V) (gl2LeftBCoact R) LinearMap.id ∘ₗ
        (gl2LeftBCoact R).toLinearMap.lTensor V := by
  refine TensorProduct.ext' fun v g ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, algShear_tmul]
  induction TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v using
      TensorProduct.inductionOn with
  | tmul v' c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For every `R`-flat `GL₂`-module `V`, the Frobenius reciprocity unit
`V ⟶ Ind_B^{GL₂}(V|_B)` is an isomorphism. -/
theorem isIso_unit_of_flat (V : GL2Mod R) [Module.Flat R V] :
    IsIso ((frobeniusReciprocity R).unit.app V) := by
  let f := (frobeniusReciprocity R).unit.app V
  have hf_val : ∀ v : V, (f v).1 =
      TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v := fun v ↦ by
    let _ := TauCeti.Comodule.Corestrict (M := V) (gl2ToB R).hom.toCoalgHom
    have hu : f = TauCeti.Comodule.inducedLift (gl2ToB R).hom.toCoalgHom
        (𝟙 (TauCeti.ComoduleCat.of R (OB R) V)) :=
      TauCeti.ComoduleCat.inducedAdjunction_unit_app (gl2ToB R).hom.toCoalgHom V
    have hv := congrArg
      (fun φ : V ⟶ (indBToGL2 R).obj ((resB R).obj V) ↦ (φ v).1) hu
    simpa only [TauCeti.ComoduleCat.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply] using
      hv.trans (TauCeti.Comodule.coe_inducedLift_apply (gl2ToB R).hom.toCoalgHom
        (𝟙 (TauCeti.ComoduleCat.of R (OB R) V)) v)
  have hinj : Function.Injective f := fun v₁ v₂ h ↦ by
    have h1 := congrArg (fun t : ((indBToGL2 R).obj ((resB R).obj V)) ↦
      TauCeti.Comodule.cofreeCounit R (OGL2 R) V (t.1 : V ⊗[R] OGL2 R)) h
    rw [hf_val, hf_val] at h1
    simpa [TauCeti.Comodule.cofreeCounit_def] using h1
  have hsurj : Function.Surjective f := fun t ↦ by
    let σG := algShear R (V := V) (AlgHom.id R (OGL2 R)) LinearMap.id
    let σA := algShear R (V := V) (gl2LeftBCoact R) LinearMap.id
    let t1 : V ⊗[R] OGL2 R := t.1
    let u : V ⊗[R] OGL2 R :=
      algShear R (V := V) (AlgHom.id R (OGL2 R)) (HopfAlgebra.antipode R) t1
    have htu : σG u = t1 :=
      LinearMap.congr_fun (algShear_id_comp_antipode R (AlgHom.id R (OGL2 R))) t1
    have hmem := (TauCeti.Comodule.mem_induced_iff (gl2ToB R).hom.toCoalgHom).mp t.2
    have hmem' := congrArg (TensorProduct.assoc R ((resB R).obj V) (OB R) (OGL2 R)) hmem
    rw [(TensorProduct.assoc R ((resB R).obj V) (OB R) (OGL2 R)).apply_symm_apply] at hmem'
    have hL : σA ((TensorProduct.mk R (OB R) (OGL2 R) (1 : OB R)).lTensor V u) =
        (TensorProduct.assoc R ((resB R).obj V) (OB R) (OGL2 R))
          ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V)).rTensor (OGL2 R)
            t1) := by
      have h1 := assoc_coactB_algShear_apply R V u
      rw [htu] at h1; exact h1.symm
    have hR : σA ((gl2LeftBCoact R).toLinearMap.lTensor V u) =
        (gl2LeftBCoact R).toLinearMap.lTensor V t1 := by
      have h1 := LinearMap.congr_fun (gl2LeftBCoact_comp_algShear R V) u
      simpa only [LinearMap.comp_apply, σG, σA, htu] using h1.symm
    have hker0 : ((TensorProduct.mk R (OB R) (OGL2 R) (1 : OB R)).lTensor V u) =
        ((gl2LeftBCoact R).toLinearMap.lTensor V u) := by
      have h1 := congrArg (algShear R (V := V) (gl2LeftBCoact R) (HopfAlgebra.antipode R))
        (hL.trans (hmem'.trans hR.symm))
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply] at h1
      change (algShear R (V := V) (gl2LeftBCoact R) (HopfAlgebra.antipode R) ∘ₗ σA) _ =
        (algShear R (V := V) (gl2LeftBCoact R) (HopfAlgebra.antipode R) ∘ₗ σA) _ at h1
      rw [algShear_antipode_comp_id R (V := V) (gl2LeftBCoact R), LinearMap.id_apply,
        LinearMap.id_apply] at h1
      exact h1
    have hker : (TensorProduct.mk R (OB R) (OGL2 R) (1 : OB R) -
        (gl2LeftBCoact R).toLinearMap).lTensor V u = 0 := by
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]; exact hker0
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact V (exact_algebraMap_sub_gl2LeftBCoact R).2 u).mp hker
    let v : V := TensorProduct.rid R V w
    have hw_eq : w = v ⊗ₜ[R] (1 : R) := ((TensorProduct.rid R V).symm_apply_apply w).symm
    have hu_eq : u = v ⊗ₜ[R] (1 : OGL2 R) := by
      rw [← hw, hw_eq, LinearMap.lTensor_tmul, Algebra.linearMap_apply,
        Algebra.algebraMap_eq_smul_one, one_smul]
    refine ⟨v, Subtype.ext ?_⟩
    change (f v).1 = t1
    rw [hf_val, ← algShear_id_tmul_one R V v, ← hu_eq]; exact htu
  have : Mono f := (forget₂ (GL2Mod R) (ModuleCat.{u} R)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).mpr hinj)
  have : Epi f := (forget₂ (GL2Mod R) (ModuleCat.{u} R)).epi_of_epi_map
    ((ModuleCat.epi_iff_surjective _).mpr hsurj)
  exact isIso_of_mono_of_epi f

end RationalGL2
