module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatPadicDefs
import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Invariance, continuity, and Hecke contractions on `quatPadicModel`

Proves rational agreement of `quatPadicComponent`, left
`Dˣ(F)`-invariance and continuity of `quatPadicModel`, and sup-norm contractions intertwining
`quatHeckeT` and central `S_w` operators on `quatPadicModel`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma quatPadicWeightMatrix_one (ℓ : ℕ) [New.ThePrime ℓ] (w : QuatWeight F) :
    quatPadicWeightMatrix ℓ w (fun _ ↦ 1) = 1 := by
  ext idx idx'; simp only [quatPadicWeightMatrix, Units.val_one, map_one, _root_.one_zpow, Finset.prod_const_one, one_mul, symMatrix_one, Matrix.one_apply]
  by_cases h : idx = idx'
  · subst h; simp
  · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτ])

omit [IsTotallyReal F] in
private lemma quatPadicWeightMatrix_mul (ℓ : ℕ) [New.ThePrime ℓ] (w : QuatWeight F)
    (A B : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ)) :
    quatPadicWeightMatrix ℓ w (fun τ ↦ A τ * B τ) =
      quatPadicWeightMatrix ℓ w A * quatPadicWeightMatrix ℓ w B := by
  ext idx idx'
  simp only [quatPadicWeightMatrix, Matrix.mul_apply, map_mul, Units.val_mul, mul_zpow, Finset.prod_mul_distrib, symMatrix_mul]
  rw [Fintype.prod_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring

omit [IsTotallyReal F] in
private lemma symMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin (n + 1)) :
    f (symMatrix n g i j) = symMatrix n (g.map f) i j := by
  have hhom : (MvPolynomial.map f).comp (symLinHom g).toRingHom =
      (symLinHom (g.map f)).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp
    · intro k; fin_cases k <;> simp [symLinHom]
  simpa [symMatrix, MvPolynomial.coeff_map, MvPolynomial.map_monomial] using congrArg
    (fun φ : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) S ↦ (φ (MvPolynomial.monomial (symExp n j) (1 : R))).coeff (symExp n i)) hhom

omit [IsTotallyReal F] in
private lemma ιℓ_weightRep (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w : QuatWeight F) (γ : D.Carrierˣ) (v : QuatWeightSpace F w) (i : QuatWeightIdx F w) :
    New.ιℓ (D.weightRep w γ v i) = (quatPadicWeightMatrix ℓ w
      (fun τ ↦ Matrix.GeneralLinearGroup.map New.ιℓ.toRingHom (D.toGL2Complex τ γ)) *ᵥ fun j ↦ New.ιℓ (v j)) i := by
  change New.ιℓ (∑ j : QuatWeightIdx F w, ((∏ τ : InfinitePlace F, ((D.toGL2Complex τ γ).det.val) ^ w.detPow τ) *
    ∏ τ : InfinitePlace F, symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (i τ) (j τ)) * v j) = _
  simp only [map_sum, map_mul, map_prod, map_zpow₀, Matrix.mulVec, dotProduct, quatPadicWeightMatrix]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
  · refine Finset.prod_congr rfl fun τ _ ↦ ?_; congr 1
    simpa [Matrix.GeneralLinearGroup.map] using RingHom.map_det New.ιℓ.toRingHom (D.toGL2Complex τ γ).val
  · exact Finset.prod_congr rfl fun τ _ ↦ symMatrix_map New.ιℓ.toRingHom _ _ _ _

/-- On rational points `D.diagEmb γ`, `quatPadicComponent D ℓ τ` agrees with
`New.ιℓ ∘ D.toGL2Complex τ`. -/
theorem quatPadicComponent_diagEmb (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (τ : InfinitePlace F) (γ : D.Carrierˣ) :
    quatPadicComponent D ℓ τ (D.diagEmb γ) =
      Matrix.GeneralLinearGroup.map New.ιℓ.toRingHom (D.toGL2Complex τ γ) := by
  have _ := NumberField.IsTotallyReal.isReal τ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quatPadicComponent, quatPadicSplitAdelic, QuatAlg.diagEmb, QuatAlg.toGL2Complex, quatComplexSplit, quatMap, quatPadicEmb]

/-- For `f ∈ DefiniteQuatForms D w K`, `quatPadicModel` is left `Dˣ(F)`-invariant. -/
theorem quatPadicModel_left_inv (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w₀ w : QuatWeight F) (M : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w) (PadicAlgCl ℓ))
    {K : Subgroup D.QuatAdelic} {f : DefiniteQuatFn D w} (hf : f ∈ DefiniteQuatForms D w K)
    (γ : D.Carrierˣ) (g : D.QuatAdelic) (i : QuatWeightIdx F w₀) :
    quatPadicModel D ℓ w₀ w M f (D.diagEmb γ * g, i) = quatPadicModel D ℓ w₀ w M f (g, i) := by
  simp only [quatPadicModel, map_mul, _root_.mul_inv_rev, hf.2.1 γ g]
  have hvec : (fun j ↦ New.ιℓ (D.weightRep w γ (f g) j)) =
      quatPadicWeightMatrix ℓ w (fun τ ↦ quatPadicComponent D ℓ τ (D.diagEmb γ)) *ᵥ fun j ↦ New.ιℓ (f g j) :=
    funext fun j ↦ by rw [ιℓ_weightRep]; simp only [quatPadicComponent_diagEmb]
  have h1 : (quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ g)⁻¹) *
        quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ (D.diagEmb γ))⁻¹)) *ᵥ
      (quatPadicWeightMatrix ℓ w (fun τ ↦ quatPadicComponent D ℓ τ (D.diagEmb γ)) *ᵥ fun j ↦ New.ιℓ (f g j)) =
      quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ g)⁻¹) *ᵥ fun j ↦ New.ιℓ (f g j) := by
    rw [Matrix.mulVec_mulVec, ← quatPadicWeightMatrix_mul, ← quatPadicWeightMatrix_mul]; simp [mul_assoc]
  rw [hvec, quatPadicWeightMatrix_mul]; exact congrArg (fun x ↦ (M *ᵥ x) i) h1

omit [IsTotallyReal F] in
private lemma continuous_symMatrix {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (n : ℕ) (A : X → Matrix (Fin 2) (Fin 2) R)
    (hA : ∀ a b : Fin 2, Continuous fun x ↦ A x a b) (i j : Fin (n + 1)) :
    Continuous fun x ↦ symMatrix n (A x) i j := by
  have hp (p : MvPolynomial (Fin 2) R) : ∀ d : Fin 2 →₀ ℕ, Continuous fun x ↦ (symLinHom (A x) p).coeff d := by
    induction p using MvPolynomial.induction_on with
    | C r => intro d; dsimp [symLinHom]; simp [MvPolynomial.coeff_C]; split_ifs <;> exact continuous_const
    | add p q hp hq => intro d; simp only [map_add, AddMonoidAlgebra.coeff_add]; exact (hp d).add (hq d)
    | mul_X p k ih =>
      intro d; simp only [map_mul, symLinHom, MvPolynomial.aeval_X, mul_add, ← mul_assoc, AddMonoidAlgebra.coeff_add]
      have hC (a b c : Fin 2) : Continuous fun x ↦ ((MvPolynomial.aeval (fun j ↦ MvPolynomial.C (A x 0 j) * MvPolynomial.X 0 +
            MvPolynomial.C (A x 1 j) * MvPolynomial.X 1) p * MvPolynomial.C (A x a b)) * MvPolynomial.X c).coeff d := by
        simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
        exact continuous_finsetSum _ fun _ _ ↦ (continuous_finsetSum _ fun _ _ ↦
          ((ih _).mul (by split_ifs <;> [exact hA a b; exact continuous_const]))).mul continuous_const
      exact (hC 0 k 0).add (hC 1 k 1)
  exact hp (MvPolynomial.monomial (symExp n j) 1) (symExp n i)

/-- For `f ∈ DefiniteQuatForms D w K`, `quatPadicModel` is continuous on `D.QuatAdelic` for each
weight coordinate `i`. -/
theorem quatPadicModel_continuous (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w₀ w : QuatWeight F) (M : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w) (PadicAlgCl ℓ))
    {K : Subgroup D.QuatAdelic} {f : DefiniteQuatFn D w} (hf : f ∈ DefiniteQuatForms D w K)
    (i : QuatWeightIdx F w₀) :
    Continuous (fun g : D.QuatAdelic ↦ quatPadicModel D ℓ w₀ w M f (g, i)) := by
  have _ := NumberField.IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace F))
  let := (quatHomeo D).isEmbedding.t2Space; let := isTopologicalRing_adelicRing D
  have hemb : Continuous (Units.embedProduct D.AdelicRing) := Units.isClosedEmbedding_embedProduct.continuous
  obtain ⟨hre, himI, himJ, himK⟩ := continuous_iff_quat.mp (MulOpposite.continuous_unop.comp (continuous_snd.comp hemb))
  have hcomp (τ : InfinitePlace F) (a b : Fin 2) : Continuous fun g : D.QuatAdelic ↦ ((quatPadicComponent D ℓ τ g)⁻¹).val a b := by
    have h1 : ∀ g : D.QuatAdelic, ((quatPadicComponent D ℓ τ g)⁻¹).val a b =
        (quatPadicSplitAdelic D ℓ τ (g⁻¹ : D.QuatAdelic).val) a b := fun g ↦ by rw [← map_inv]; rfl
    simp_rw [h1]; fin_cases a <;> fin_cases b <;> dsimp [quatPadicSplitAdelic] <;> fun_prop
  have hmat (j k : QuatWeightIdx F w) : Continuous fun g : D.QuatAdelic ↦
      quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ g)⁻¹) j k :=
    Continuous.mul (continuous_finsetProd _ fun τ _ ↦ Continuous.zpow₀
      (by change Continuous fun g : D.QuatAdelic ↦ (((quatPadicComponent D ℓ τ g)⁻¹).val).det
          simp only [Matrix.det_fin_two]; exact ((hcomp τ 0 0).mul (hcomp τ 1 1)).sub ((hcomp τ 0 1).mul (hcomp τ 1 0))) _
      fun g ↦ Or.inl ((quatPadicComponent D ℓ τ g)⁻¹.det.ne_zero))
      (continuous_finsetProd _ fun τ _ ↦ continuous_symMatrix (w.k τ - 2) (fun g ↦ ((quatPadicComponent D ℓ τ g)⁻¹).val) (hcomp τ) (j τ) (k τ))
  simp only [quatPadicModel, Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    (hmat j k).mul (hf.1.comp fun v ↦ New.ιℓ (v k)).continuous)

omit [IsTotallyReal F] in
private lemma norm_sum_le_of_nonarch {α ι : Type*} [NormedField α]
    (hna : IsNonarchimedean (norm : α → ℝ)) (s : Finset ι) (f : ι → α) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

omit [IsTotallyReal F] in
private lemma quatAdelic_ext' {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

omit [IsTotallyReal F] in
private lemma evalAt_singleQuatUnit_self' {D : QuatAlg F} (v : New.FinPlace F) (x : (D.atFinPlace v)ˣ) :
    D.evalAt v (D.singleQuatUnit v x) = x :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((x : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imI) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imJ) v = _; simp) (by change (New.singleAdele v (x : D.atFinPlace v).imK) v = _; simp)

omit [IsTotallyReal F] in
private lemma evalAt_singleQuatUnit_ne' {D : QuatAlg F} {v w : New.FinPlace F} (h : w ≠ v) (x : (D.atFinPlace v)ˣ) :
    D.evalAt w (D.singleQuatUnit v x) = 1 :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((x : D.atFinPlace v).re - 1)) w = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imI) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imJ) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imK) w = 0; simp [New.singleAdele_of_ne h])

omit [IsTotallyReal F] in
private lemma quatPadicComponent_singleQuatUnit_of_ne (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ]
    [New.PadicIso ℓ] {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∉ v.asIdeal)
    (τ : InfinitePlace F) (u : (D.atFinPlace v)ˣ) :
    quatPadicComponent D ℓ τ (D.singleQuatUnit v u) = 1 := by
  have hne : New.placeOfEmb (quatPadicEmb ℓ τ) ≠ v := by rintro rfl; exact hv (New.natCast_mem_placeOfEmb (σ := quatPadicEmb ℓ τ))
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatPadicComponent, quatPadicSplitAdelic, QuatAlg.singleQuatUnit, New.adeleExtension, hne]

omit [IsTotallyReal F] in
private lemma eval_singleQuatUnit_mem_of_isMaximalCompactAt (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) (hK_max : IsMaximalCompactAt D K v φ_v) {k : D.QuatAdelic} (hk : k ∈ K) :
    D.singleQuatUnit v (D.evalAt v k) ∈ K := by
  obtain ⟨gk, hgk⟩ := hK_max.2 k hk
  have hge : D.evalAt v k = Units.map φ_v.symm.toMonoidHom
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) gk) :=
    Units.ext <| by simpa using congrArg Units.val (congrArg (Units.map φ_v.symm.toMonoidHom) hgk.symm)
  rw [hge]; exact hK_max.1 gk

omit [IsTotallyReal F] in
private lemma exists_decompQuotientEquiv_of_isMaximalCompactAt (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (Kv : Subgroup (GL (Fin 2) (New.LocField v)))
    (hKv : Kv = Subgroup.map (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))) ⊤)
    (K : Subgroup D.QuatAdelic) (hK_max : IsMaximalCompactAt D K v φ_v) (x₀ : GL (Fin 2) (New.LocField v)) :
    ∃ (e' : DoubleCoset.DecompQuotient K K (D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom x₀)) ≃
        DoubleCoset.DecompQuotient Kv Kv x₀),
      ∀ q, ∃ hk : (Units.map φ_v.toMonoidHom) (D.evalAt v q.out) ∈ Kv,
        e' q = QuotientGroup.mk ⟨(Units.map φ_v.toMonoidHom) (D.evalAt v q.out), hk⟩ := by
  classical
  let had (h : GL (Fin 2) (New.LocField v)) : D.QuatAdelic := D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom h)
  let ψ : D.QuatAdelic →* GL (Fin 2) (New.LocField v) := (Units.map φ_v.toMonoidHom).comp (D.evalAt v)
  have hK_map : K.map ψ = Kv := by
    subst hKv; ext m; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, ψ, MonoidHom.comp_apply]
    exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ hK_max.2 k hk,
      fun ⟨gk, h⟩ ↦ ⟨had _, hK_max.1 gk, Units.ext <| by simp [had, evalAt_singleQuatUnit_self', h]⟩⟩
  let H : Subgroup D.QuatAdelic :=
    { carrier := {z | ∃ k ∈ K, ∀ w ≠ v, D.evalAt w z = D.evalAt w k}, one_mem' := ⟨1, K.one_mem, fun _ _ ↦ rfl⟩
      mul_mem' := fun ⟨ka, hka, ha⟩ ⟨kb, hkb, hb⟩ ↦ ⟨ka * kb, K.mul_mem hka hkb, fun w hw ↦ by simp [ha w hw, hb w hw]⟩
      inv_mem' := fun ⟨ka, hka, ha⟩ ↦ ⟨ka⁻¹, K.inv_mem hka, fun w hw ↦ by simp [ha w hw]⟩ }
  have hψg₀ : ψ (had x₀) = x₀ := Units.ext <| by simp [ψ, had, evalAt_singleQuatUnit_self']
  let e := DoubleCoset.decompQuotientEquivMapOfKerInfLe ψ K K H (had x₀) hψg₀
    (fun k hk ↦ ⟨k, hk, fun _ _ ↦ rfl⟩) (fun y hy ↦ ⟨y, hy, fun w hw ↦ by simp [had, evalAt_singleQuatUnit_ne' hw]⟩)
    (fun z ⟨hzker, k, hk, hzk⟩ ↦ by
      have hz_v : D.evalAt v z = 1 := Units.ext <| by simpa [ψ] using congrArg Units.val (congrArg (Units.map φ_v.symm.toMonoidHom) hzker)
      have hzeq : z = (D.singleQuatUnit v (D.evalAt v k))⁻¹ * k := quatAdelic_ext' fun w ↦ by
        by_cases hw : w = v
        · subst hw; simp [hz_v, evalAt_singleQuatUnit_self']
        · simp [hzk w hw, evalAt_singleQuatUnit_ne' hw]
      rw [hzeq]; exact K.mul_mem (K.inv_mem (eval_singleQuatUnit_mem_of_isMaximalCompactAt D v φ_v K hK_max hk)) hk)
  refine ⟨e.trans (Equiv.cast (by rw [hK_map])), fun q ↦ ⟨hK_map ▸ Subgroup.mem_map.mpr ⟨q.out, q.out.2, rfl⟩, ?_⟩⟩
  have h1 : e q = QuotientGroup.mk (ψ.subgroupMap K q.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    exact DoubleCoset.decompQuotientEquivMapOfKerInfLe_mk ψ K K H (had x₀) hψg₀ _ _ _ q.out
  change Equiv.cast (by rw [hK_map]) (e q) = _; rw [h1]; generalize hK_map = hKm; subst hKm; rfl

private lemma decomp_mul_rearrange {G : Type*} [Group G] (g q r x y k : G)
    (hcomm : x * (r⁻¹ * q) = (r⁻¹ * q) * x) (h1 : y * k = r * x) : g * (q * x) = (g * y) * (k * (r⁻¹ * q)) := by
  conv_lhs => rw [← mul_inv_cancel_left r q, mul_assoc r, ← hcomm, ← mul_assoc r, ← h1]
  simp only [mul_assoc]

private lemma mem_map_of_eq {G H : Type*} [Group G] [Group H] {K : Subgroup H} {f : G →* H}
    (hK : K = Subgroup.map f ⊤) {x : H} (hx : x ∈ K) : ∃ g, f g = x := by subst hK; simpa using hx

omit [IsTotallyReal F] in
private lemma quatHeckeOp_eq_sum_of_isMaximalCompactAt (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (Kv : Subgroup (GL (Fin 2) (New.LocField v)))
    (hKv : Kv = Subgroup.map (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))) ⊤)
    (K : Subgroup D.QuatAdelic) (hK_open : IsOpen (K : Set D.QuatAdelic))
    (hK_cpt : IsCompact (K : Set D.QuatAdelic)) (hK_max : IsMaximalCompactAt D K v φ_v)
    (x₀ : GL (Fin 2) (New.LocField v)) [Fintype (DoubleCoset.DecompQuotient Kv Kv x₀)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ u ∈ K, ∀ g, f (g * u) = f g) (g : D.QuatAdelic) :
    quatHeckeOp (D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom x₀)) K f g =
      ∑ m : DoubleCoset.DecompQuotient Kv Kv x₀,
        f (g * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom ((m.out : GL (Fin 2) (New.LocField v)) * x₀))) := by
  classical
  let had (h : GL (Fin 2) (New.LocField v)) : D.QuatAdelic := D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom h)
  obtain ⟨e', he'⟩ := exists_decompQuotientEquiv_of_isMaximalCompactAt D v φ_v Kv hKv K hK_max x₀
  have : Finite (DoubleCoset.DecompQuotient K K (D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom x₀))) := finite_decompQuotient_quat hK_open hK_cpt _
  have : Fintype (DoubleCoset.DecompQuotient K K (D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom x₀))) := Fintype.ofFinite _
  rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  refine Fintype.sum_equiv e' _ _ fun q ↦ ?_
  dsimp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  obtain ⟨hk, hq_mk⟩ := he' q
  let ψq : GL (Fin 2) (New.LocField v) := (Units.map φ_v.toMonoidHom) (D.evalAt v q.out)
  obtain ⟨gk, hgk⟩ := mem_map_of_eq hKv (DoubleCoset.conj_mem_of_mk_eq x₀ ((QuotientGroup.out_eq' (e' q)).trans hq_mk))
  have hkv_K : had (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψq) * x₀) ∈ K := by
    rw [show had (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψq) * x₀) =
      D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) gk)) from
      congrArg (D.singleQuatUnit v) (congrArg (Units.map φ_v.symm.toMonoidHom) hgk.symm)]; exact hK_max.1 gk
  let r := D.singleQuatUnit v (D.evalAt v q.out)
  have hr_K : r ∈ K := eval_singleQuatUnit_mem_of_isMaximalCompactAt D v φ_v K hK_max q.out.2
  have hr_eq : r = had ψq := congrArg (D.singleQuatUnit v) (Units.ext <| by simp [ψq])
  have hcomm : had x₀ * (r⁻¹ * (q.out : D.QuatAdelic)) = (r⁻¹ * (q.out : D.QuatAdelic)) * had x₀ :=
    quatAdelic_ext' fun w ↦ by
      simp only [map_mul, map_inv]
      by_cases hw : w = v
      · subst hw; simp [r, evalAt_singleQuatUnit_self']
      · simp [r, had, evalAt_singleQuatUnit_ne' hw]
  have hmul (a b : GL (Fin 2) (New.LocField v)) : had (a * b) = had a * had b := by simp [had, map_mul]
  have h1 : had ((e' q).out * x₀) * had (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψq) * x₀) = r * had x₀ := by
    rw [← hmul, show ((e' q).out : GL (Fin 2) (New.LocField v)) * x₀ *
      (x₀⁻¹ * (((e' q).out : GL (Fin 2) (New.LocField v))⁻¹ * ψq) * x₀) = ψq * x₀ by group, hmul, hr_eq]
  rw [decomp_mul_rearrange g q.out r (had x₀) (had ((e' q).out * x₀)) _ hcomm h1]
  exact hf _ (K.mul_mem hkv_K (K.mul_mem (K.inv_mem hr_K) q.out.2)) _

/-- Sup-norm contractions intertwining `quatHeckeT` / `S_v` on `quatPadicModel` at a maximal-compact
place `v` (scalar `1` when `v ∤ ℓ`, nonzero scalar `b` when `v ∣ ℓ` with weight fixed at `v`). -/
theorem exists_quatPadicModel_hecke_contractions (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ]
    [New.PadicIso ℓ] (w₀ : QuatWeight F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    ∃ (b_T b_S : PadicAlgCl ℓ)
      (opT opS : Module.End (PadicAlgCl ℓ) (D.QuatAdelic × QuatWeightIdx F w₀ → PadicAlgCl ℓ)),
      b_T ≠ 0 ∧ b_S ≠ 0 ∧ ((ℓ : 𝓞 F) ∉ v.asIdeal → b_T = 1 ∧ b_S = 1) ∧
      (∀ (G : D.QuatAdelic × QuatWeightIdx F w₀ → PadicAlgCl ℓ) (r : ℝ),
        (∀ x, ‖G x‖ ≤ r) → (∀ x, ‖opT G x‖ ≤ r) ∧ (∀ x, ‖opS G x‖ ≤ r)) ∧
      ∀ (w : QuatWeight F) (K : Subgroup D.QuatAdelic),
        IsOpen (K : Set D.QuatAdelic) → IsCompact (K : Set D.QuatAdelic) → IsMaximalCompactAt D K v φ_v →
        ∀ (M : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w) (PadicAlgCl ℓ)),
          (∀ h : GL (Fin 2) (New.LocField v),
            let g := D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom h)
            M * quatPadicWeightMatrix ℓ w (fun τ ↦ quatPadicComponent D ℓ τ g) =
              quatPadicWeightMatrix ℓ w₀ (fun τ ↦ quatPadicComponent D ℓ τ g) * M) →
          ∀ (f : DefiniteQuatFn D w), f ∈ DefiniteQuatForms D w K →
            opT (quatPadicModel D ℓ w₀ w M f) = b_T • quatPadicModel D ℓ w₀ w M (quatHeckeT D v φ_v K f) ∧
            opS (quatPadicModel D ℓ w₀ w M f) = b_S • quatPadicModel D ℓ w₀ w M
              (quatRightTranslate (D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) f) := by
  classical
  have _ := NumberField.IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace F))
  let Kv : Subgroup (GL (Fin 2) (New.LocField v)) :=
    Subgroup.map (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))) ⊤
  let Mv : Subring (Matrix (Fin 2) (Fin 2) (New.LocField v)) :=
    { carrier := {m | ∀ i j, m i j ∈ New.LocInt v}, zero_mem' _ _ := zero_mem _
      one_mem' i j := by simp only [Matrix.one_apply]; split_ifs <;> simp [one_mem, zero_mem]
      add_mem' ha hb i j := add_mem (ha i j) (hb i j), neg_mem' ha i j := neg_mem (ha i j)
      mul_mem' ha hb i j := sum_mem fun k _ ↦ mul_mem (ha i k) (hb k j) }
  have hKv_eq : (Kv : Set (GL (Fin 2) (New.LocField v))) = (Mv.toSubmonoid.units : Set _) := by
    ext g; simp only [SetLike.mem_coe, Subgroup.mem_map, Subgroup.mem_top, true_and, Kv, Submonoid.mem_units_iff, Mv]
    refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ ⟨fun i j ↦ (m.val i j).2, fun i j ↦ (m.inv i j).2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hmap (m₁ m₂ : Matrix (Fin 2) (Fin 2) (New.LocInt v)) (hm : m₁.map (algebraMap (New.LocInt v) (New.LocField v)) *
        m₂.map (algebraMap (New.LocInt v) (New.LocField v)) = 1) : m₁ * m₂ = 1 := Matrix.ext fun i j ↦ Subtype.ext <| by
      change (algebraMap (New.LocInt v) (New.LocField v)) ((m₁ * m₂) i j) = (algebraMap (New.LocInt v) (New.LocField v)) ((1 : Matrix (Fin 2) (Fin 2) (New.LocInt v)) i j)
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hm i) j
    exact ⟨⟨fun i j ↦ ⟨g.val i j, h1 i j⟩, fun i j ↦ ⟨g.inv i j, h2 i j⟩, hmap _ _ g.val_inv, hmap _ _ g.inv_val⟩, rfl⟩
  have hKv_open : IsOpen (Kv : Set (GL (Fin 2) (New.LocField v))) := by
    rw [hKv_eq]; refine Submonoid.isOpen_units ?_; change IsOpen (Mv : Set (Matrix (Fin 2) (Fin 2) (New.LocField v)))
    rw [show (Mv : Set (Matrix (Fin 2) (Fin 2) (New.LocField v))) = ⋂ p : Fin 2 × Fin 2,
      (fun m : Matrix (Fin 2) (Fin 2) (New.LocField v) ↦ m p.1 p.2) ⁻¹' (New.LocInt v : Set (New.LocField v)) by ext m; simp [Mv]]
    exact isOpen_iInter_of_finite fun p ↦ (Valued.isOpen_integer (New.LocField v)).preimage ((continuous_apply p.2).comp (continuous_apply p.1))
  have hKv_cpt : IsCompact (Kv : Set (GL (Fin 2) (New.LocField v))) := by
    rw [hKv_eq]; refine Submonoid.units_isCompact ?_; change IsCompact (Mv : Set (Matrix (Fin 2) (Fin 2) (New.LocField v)))
    rw [show (Mv : Set (Matrix (Fin 2) (Fin 2) (New.LocField v))) = Set.pi Set.univ fun i : Fin 2 ↦ Set.pi Set.univ fun j : Fin 2 ↦ (New.LocInt v : Set (New.LocField v)) from
      Set.ext fun m ↦ ⟨fun hm i _ j _ ↦ hm i j, fun hm i j ↦ hm i trivial j trivial⟩]
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ New.isCompact_LocInt v
  let x₀ : GL (Fin 2) (New.LocField v) := TauCeti.diagGL ![New.uniformizer v, 1]
  have hx₀_fin : Finite (DoubleCoset.DecompQuotient Kv Kv x₀) := by
    have : DiscreteTopology (GL (Fin 2) (New.LocField v) ⧸ Kv) := QuotientGroup.discreteTopology hKv_open
    let img := (QuotientGroup.mk : GL (Fin 2) (New.LocField v) → GL (Fin 2) (New.LocField v) ⧸ Kv) '' DoubleCoset.doubleCoset x₀ Kv Kv
    have : Finite img := (((hKv_cpt.mul isCompact_singleton).mul hKv_cpt).image QuotientGroup.continuous_mk).finite_of_discrete.to_subtype
    exact Finite.of_injective (fun q : DoubleCoset.DecompQuotient Kv Kv x₀ ↦
      (⟨((q.out : GL (Fin 2) (New.LocField v)) * x₀ : _), ⟨_, DoubleCoset.mem_doubleCoset.mpr ⟨q.out, q.out.2, 1, Kv.one_mem, by simp⟩, rfl⟩⟩ : img))
      fun q₁ q₂ h ↦ DoubleCoset.mk_out_mul_injective Kv Kv x₀ (congrArg Subtype.val h)
  have : Fintype (DoubleCoset.DecompQuotient Kv Kv x₀) := Fintype.ofFinite _
  let had (h : GL (Fin 2) (New.LocField v)) : D.QuatAdelic := D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom h)
  let W₀ (h : GL (Fin 2) (New.LocField v)) : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w₀) (PadicAlgCl ℓ) :=
    quatPadicWeightMatrix ℓ w₀ fun τ ↦ quatPadicComponent D ℓ τ (had h)
  let hS : GL (Fin 2) (New.LocField v) := TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]
  let hT (m : DoubleCoset.DecompQuotient Kv Kv x₀) : GL (Fin 2) (New.LocField v) := (m.out : _) * x₀
  have hW₀_unram (hv : (ℓ : 𝓞 F) ∉ v.asIdeal) (h) : W₀ h = 1 := by simp only [W₀, had, quatPadicComponent_singleQuatUnit_of_ne D ℓ hv, quatPadicWeightMatrix_one]
  let M_T : ℝ := ∑ m, ∑ i, ∑ j, ‖W₀ (hT m) i j‖
  let M_S : ℝ := ∑ i, ∑ j, ‖W₀ hS i j‖
  have hℓ_lt : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by rw [New.norm_p_eq_inv]; exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : ℓ.Prime).one_lt)
  obtain ⟨N_T, hN_T⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr <| show 0 < M_T + 1 by positivity) hℓ_lt
  obtain ⟨N_S, hN_S⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr <| show 0 < M_S + 1 by positivity) hℓ_lt
  let b_T : PadicAlgCl ℓ := if (ℓ : 𝓞 F) ∈ v.asIdeal then (ℓ : PadicAlgCl ℓ) ^ N_T else 1
  let b_S : PadicAlgCl ℓ := if (ℓ : 𝓞 F) ∈ v.asIdeal then (ℓ : PadicAlgCl ℓ) ^ N_S else 1
  have hscale {M : ℝ} (hMpos : 0 < M + 1) {N : ℕ} (hN : ‖(ℓ : PadicAlgCl ℓ)‖ ^ N < (M + 1)⁻¹) (W : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w₀) (PadicAlgCl ℓ))
      (hWM : ∀ i j, ‖W i j‖ ≤ M) (hun : (ℓ : 𝓞 F) ∉ v.asIdeal → W = 1) (i j : QuatWeightIdx F w₀) :
      ‖(if (ℓ : 𝓞 F) ∈ v.asIdeal then (ℓ : PadicAlgCl ℓ) ^ N else 1) * W i j‖ ≤ 1 := by
    split_ifs with hv
    · rw [norm_mul, norm_pow]; exact (mul_le_mul hN.le (hWM i j) (norm_nonneg _) (by positivity)).trans <|
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (inv_mul_cancel₀ hMpos.ne')
    · rw [one_mul, hun hv, Matrix.one_apply]; split_ifs <;> simp
  have hmat_le (W : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w₀) (PadicAlgCl ℓ)) (i j) : ‖W i j‖ ≤ ∑ a, ∑ b, ‖W a b‖ :=
    (Finset.single_le_sum (f := fun b ↦ ‖W i b‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (f := fun a ↦ ∑ b, ‖W a b‖) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hnorm_T (m) (i j) : ‖b_T * W₀ (hT m) i j‖ ≤ 1 := hscale (by positivity) hN_T (W₀ (hT m)) (fun i j ↦ (hmat_le _ i j).trans <|
    Finset.single_le_sum (f := fun m ↦ ∑ a, ∑ b, ‖W₀ (hT m) a b‖) (fun _ _ ↦ by positivity) (Finset.mem_univ m)) (fun hv ↦ hW₀_unram hv _) i j
  have hnorm_S (i j) : ‖b_S * W₀ hS i j‖ ≤ 1 := hscale (by positivity) hN_S (W₀ hS) (hmat_le _) (fun hv ↦ hW₀_unram hv _) i j
  let opT : Module.End (PadicAlgCl ℓ) (D.QuatAdelic × QuatWeightIdx F w₀ → PadicAlgCl ℓ) :=
    { toFun G x := ∑ m, b_T * (W₀ (hT m) *ᵥ fun j ↦ G (x.1 * had (hT m), j)) x.2
      map_add' G₁ G₂ := by ext ⟨g, i⟩; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      map_smul' c G := by ext ⟨g, i⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  let opS : Module.End (PadicAlgCl ℓ) (D.QuatAdelic × QuatWeightIdx F w₀ → PadicAlgCl ℓ) :=
    { toFun G x := b_S * (W₀ hS *ᵥ fun j ↦ G (x.1 * had hS, j)) x.2
      map_add' G₁ G₂ := by ext ⟨g, i⟩; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      map_smul' c G := by ext ⟨g, i⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hb_ne (N : ℕ) : (if (ℓ : 𝓞 F) ∈ v.asIdeal then (ℓ : PadicAlgCl ℓ) ^ N else 1) ≠ 0 := by split_ifs <;> [exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero); exact one_ne_zero]
  refine ⟨b_T, b_S, opT, opS, hb_ne N_T, hb_ne N_S, fun hv ↦ by simp [b_T, b_S, hv], ?_, ?_⟩
  · intro G r hr; have hr0 : 0 ≤ r := (norm_nonneg (G (1, fun _ ↦ ⟨0, Nat.succ_pos _⟩))).trans (hr _)
    refine ⟨fun ⟨g, i⟩ ↦ norm_sum_le_of_nonarch (PadicAlgCl.isNonarchimedean ℓ) _ _ hr0 fun m _ ↦ ?_, fun ⟨g, i⟩ ↦ ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine norm_sum_le_of_nonarch (PadicAlgCl.isNonarchimedean ℓ) _ _ hr0 fun j _ ↦ ?_
      rw [← mul_assoc, norm_mul]; exact (mul_le_mul_of_nonneg_right (hnorm_T m i j) (norm_nonneg _)).trans (by simpa using hr (g * had (hT m), j))
    · simp only [opS, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Finset.mul_sum]; refine norm_sum_le_of_nonarch (PadicAlgCl.isNonarchimedean ℓ) _ _ hr0 fun j _ ↦ ?_
      rw [← mul_assoc, norm_mul]; exact (mul_le_mul_of_nonneg_right (hnorm_S i j) (norm_nonneg _)).trans (by simpa using hr (g * had hS, j))
  · intro w K hK_open hK_cpt hK_max M hM f hf
    have hW₀_mul (h₁ h₂) : W₀ (h₁ * h₂) = W₀ h₁ * W₀ h₂ := by simp [W₀, had, map_mul, quatPadicWeightMatrix_mul]
    have hright (h : GL (Fin 2) (New.LocField v)) (g : D.QuatAdelic) (i : QuatWeightIdx F w₀) :
        (W₀ h *ᵥ fun i' ↦ quatPadicModel D ℓ w₀ w M f (g * had h, i')) i = quatPadicModel D ℓ w₀ w M (quatRightTranslate (had h) f) (g, i) := by
      have hsub : (fun i' ↦ quatPadicModel D ℓ w₀ w M f (g * had h, i')) = W₀ h⁻¹ *ᵥ fun i' ↦ quatPadicModel D ℓ w₀ w M (quatRightTranslate (had h) f) (g, i') := by
        ext i'; simp only [quatPadicModel, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, map_mul, _root_.mul_inv_rev, quatPadicWeightMatrix_mul, Matrix.mulVec_mulVec]
        rw [← Matrix.mul_assoc M, show M * quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ (had h))⁻¹) = W₀ h⁻¹ * M by simpa [W₀, had, map_inv] using hM h⁻¹, Matrix.mul_assoc]
      rw [hsub, Matrix.mulVec_mulVec, ← hW₀_mul, mul_inv_cancel, show W₀ 1 = 1 by simp [W₀, had, map_one, quatPadicWeightMatrix_one], Matrix.one_mulVec]
    have hhecke (g : D.QuatAdelic) : quatHeckeT D v φ_v K f g = ∑ m, f (g * had (hT m)) := quatHeckeOp_eq_sum_of_isMaximalCompactAt D v φ_v Kv rfl K hK_open hK_cpt hK_max x₀ hf.2.2 g
    refine ⟨?_, by ext ⟨g, i⟩; exact congrArg (b_S * ·) (hright hS g i)⟩
    ext ⟨g, i⟩; simp only [opT, LinearMap.coe_mk, AddHom.coe_mk, hright (hT _), Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 1; simp only [quatPadicModel, hhecke g, map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm]; rfl

end Lib.HilbertGalois
