module

public import Lib.General.Groups.RationalGL2.NormUCochainsMap
import Lib.General.Groups.RationalGL2.NormUCofreeAcyclic
import Mathlib.Tactic.Lemma

/-!
# Functorial `T`-invariant `U`-cochain complexes for `BorelNormComparison`

Split off from `BorelNormComparison` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

namespace BorelNormComparisonHelper

noncomputable abbrev borelCofreeShortComplex (M : BMod R) : ShortComplex (BMod R) :=
  let η := (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).unit
  ShortComplex.mk (η.app M) (Limits.cokernel.π (η.app M)) (Limits.cokernel.condition _)

lemma borelCofreeShortComplex_shortExact (M : BMod R) :
    (borelCofreeShortComplex R M).ShortExact :=
  let U := forget₂ (BMod R) (ModuleCat.{u} R)
  let η := (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).unit
  have hη : Mono (η.app M) := U.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 (by
    change Function.Injective (η.app M).toLinearMap
    rw [TauCeti.ComoduleCat.cofreeAdjunction_unit_app_toLinearMap]
    exact TauCeti.Comodule.coact_injective))
  { exact := ShortComplex.exact_cokernel (η.app M), mono_f := hη, epi_g := inferInstance }

noncomputable def uCochainsMapTHom {M N : BMod R} (f : M ⟶ N) :
    (n : ℕ) →
      letI := uCochainsTComodule R M n; letI := uCochainsTComodule R N n
      TauCeti.Comodule.Hom R (OT R)
        (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n)
        (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj N) n)
  | 0 => (resT R).map f
  | n + 1 =>
    letI := uCochainsTComodule R M n; letI := uCochainsTComodule R N n
    letI := ouConjComodule R
    TauCeti.Comodule.Hom.tensorMap (uCochainsMapTHom f n)
      (TauCeti.Comodule.Hom.id R (OT R) (OU R))

lemma uCochainsMapTHom_toLinearMap {M N : BMod R} (f : M ⟶ N) (n : ℕ) :
    letI := uCochainsTComodule R M n; letI := uCochainsTComodule R N n
    (uCochainsMapTHom R f n).toLinearMap =
      TauCeti.Comodule.Cohomology.cochainsMap ((resU R).map f) n := by
  induction n with
  | zero => rw [TauCeti.Comodule.Cohomology.cochainsMap_zero]; rfl
  | succ n ih =>
    let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n; let _ := ouConjComodule R
    rw [TauCeti.Comodule.Cohomology.cochainsMap_succ, LinearMap.rTensor_def]
    change TensorProduct.map (uCochainsMapTHom R f n).toLinearMap LinearMap.id = _
    rw [ih]

lemma uCochainsMapTHom_fixedMap_val {M N : BMod R} (f : M ⟶ N) (n : ℕ)
    (x : uCochainsTInv R M n) :
    letI := uCochainsTComodule R M n; letI := uCochainsTComodule R N n
    ((uCochainsMapTHom R f n).fixedMap x).1 =
      TauCeti.Comodule.Cohomology.cochainsMap ((resU R).map f) n x.1 := by
  let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n
  exact (TauCeti.Comodule.Hom.fixedMap_apply _ _).trans
    (LinearMap.congr_fun (uCochainsMapTHom_toLinearMap R f n) x.1)

lemma uCochainsMapTHom_id (M : BMod R) (n : ℕ) :
    letI := uCochainsTComodule R M n
    (uCochainsMapTHom R (𝟙 M) n).toLinearMap = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ := uCochainsTComodule R M n; let _ := ouConjComodule R
    change TensorProduct.map (uCochainsMapTHom R (𝟙 M) n).toLinearMap LinearMap.id = LinearMap.id
    rw [ih, TensorProduct.map_id]

lemma uCochainsMapTHom_comp {M N P : BMod R} (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    letI := uCochainsTComodule R M n; letI := uCochainsTComodule R N n
    letI := uCochainsTComodule R P n
    (uCochainsMapTHom R (f ≫ g) n).toLinearMap =
      (uCochainsMapTHom R g n).toLinearMap ∘ₗ (uCochainsMapTHom R f n).toLinearMap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n
    let _ := uCochainsTComodule R P n; let _ := ouConjComodule R
    change TensorProduct.map (uCochainsMapTHom R (f ≫ g) n).toLinearMap LinearMap.id =
      TensorProduct.map (uCochainsMapTHom R g n).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map (uCochainsMapTHom R f n).toLinearMap LinearMap.id
    rw [← TensorProduct.map_comp, LinearMap.comp_id, ih]

lemma uCochainsMapTHom_zero {M N : BMod R} (n : ℕ) :
    letI := uCochainsTComodule R M n; letI := uCochainsTComodule R N n
    (uCochainsMapTHom R (0 : M ⟶ N) n).toLinearMap = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n; let _ := ouConjComodule R
    refine TensorProduct.ext' fun x h ↦ ?_
    change (uCochainsMapTHom R (0 : M ⟶ N) n).toLinearMap x ⊗ₜ[R] h = 0
    rw [ih, LinearMap.zero_apply, TensorProduct.zero_tmul]

noncomputable def uCochainComplexTInvMap {M N : BMod R} (f : M ⟶ N) :
    uCochainComplexTInv R M ⟶ uCochainComplexTInv R N :=
  CochainComplex.ofHom
    (fun n ↦
      letI := uCochainsTComodule R M n; letI := uCochainsTComodule R N n
      ModuleCat.ofHom (uCochainsMapTHom R f n).fixedMap)
    (fun n ↦ by
      apply ModuleCat.hom_ext; ext x
      simp only [uCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
      apply Subtype.ext
      let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n
      let _ := uCochainsTComodule R M (n + 1); let _ := uCochainsTComodule R N (n + 1)
      have h1 : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj N) n
          ((uCochainsMapTHom R f n).fixedMap x).1 =
          TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj N) n
            (TauCeti.Comodule.Cohomology.cochainsMap ((resU R).map f) n x.1) :=
        congrArg _ (uCochainsMapTHom_fixedMap_val R f n x)
      have h2 := uCochainsMapTHom_fixedMap_val R f (n + 1)
        ⟨TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n x.1,
          uD_mapsTo_tFixed R M n x⟩
      exact h1.trans ((LinearMap.congr_fun
        (TauCeti.Comodule.Cohomology.d_comp_cochainsMap ((resU R).map f) n) x.1).trans h2.symm))

noncomputable def uCochainComplexTInvFunctor :
    BMod R ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj M := uCochainComplexTInv R M
  map f := uCochainComplexTInvMap R f
  map_id M := by
    ext n x; apply Subtype.ext
    let _ := uCochainsTComodule R M n
    exact (TauCeti.Comodule.Hom.fixedMap_apply (uCochainsMapTHom R (𝟙 M) n) x).trans
      (LinearMap.congr_fun (uCochainsMapTHom_id R M n) x.1)
  map_comp {M N P} f g := by
    ext n x; apply Subtype.ext
    let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n
    let _ := uCochainsTComodule R P n
    change ((uCochainsMapTHom R (f ≫ g) n).fixedMap x).1 =
      ((uCochainsMapTHom R g n).fixedMap ((uCochainsMapTHom R f n).fixedMap x)).1
    erw [TauCeti.Comodule.Hom.fixedMap_apply, TauCeti.Comodule.Hom.fixedMap_apply,
      TauCeti.Comodule.Hom.fixedMap_apply]
    exact LinearMap.congr_fun (uCochainsMapTHom_comp R f g n) x.1

instance : (uCochainComplexTInvFunctor R).PreservesZeroMorphisms where
  map_zero M N := by
    ext n x; apply Subtype.ext
    let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n
    exact (TauCeti.Comodule.Hom.fixedMap_apply (uCochainsMapTHom R (0 : M ⟶ N) n) x).trans
      (LinearMap.congr_fun (uCochainsMapTHom_zero R n) x.1)

lemma normUCochainsMap_id (M : BMod R) (n : ℕ) :
    normUCochainsMap R (𝟙 M) n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih => change TensorProduct.map _ LinearMap.id = _; rw [ih, TensorProduct.map_id]

lemma normUCochainsMap_comp {M N P : BMod R} (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    normUCochainsMap R (f ≫ g) n = normUCochainsMap R g n ∘ₗ normUCochainsMap R f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.map _ LinearMap.id =
      TensorProduct.map _ LinearMap.id ∘ₗ TensorProduct.map _ LinearMap.id
    rw [← TensorProduct.map_comp, LinearMap.comp_id, ih]

lemma normUCochainsMap_zero (M N : BMod R) (n : ℕ) :
    normUCochainsMap R (0 : M ⟶ N) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine TensorProduct.ext' fun x h ↦ ?_
    change normUCochainsMap R (0 : M ⟶ N) n x ⊗ₜ[R] h = 0
    rw [ih, LinearMap.zero_apply, TensorProduct.zero_tmul]

noncomputable def normUCochainComplexTInvFunctor :
    BMod R ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj M := normUCochainComplexTInv R M
  map f := normUCochainComplexTInvMap R f
  map_id M := by
    ext n x; apply Subtype.ext; change normUCochainsMap R (𝟙 M) n x.1 = x.1
    rw [normUCochainsMap_id]; rfl
  map_comp {M N P} f g := by
    ext n x; apply Subtype.ext; change normUCochainsMap R (f ≫ g) n x.1 = _
    rw [normUCochainsMap_comp]; rfl

instance : (normUCochainComplexTInvFunctor R).PreservesZeroMorphisms where
  map_zero M N := by
    ext n x; apply Subtype.ext; change normUCochainsMap R (0 : M ⟶ N) n x.1 = 0
    rw [normUCochainsMap_zero]; rfl

lemma cochainsCorestrictMap_bToU_comp_cochainsMap {M N : BMod R} (f : M ⟶ N) (n : ℕ) :
    let ψM : M →ₗ[R] (resU R).obj M :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let ψN : N →ₗ[R] (resU R).obj N :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cochainsCorestrictMap R (bToU R).hom ψN n ∘ₗ TauCeti.Comodule.Cohomology.cochainsMap f n =
      TauCeti.Comodule.Cohomology.cochainsMap ((resU R).map f) n ∘ₗ
        cochainsCorestrictMap R (bToU R).hom ψM n := by
  induction n with
  | zero => ext x; rw [TauCeti.Comodule.Cohomology.cochainsMap_zero, TauCeti.Comodule.Cohomology.cochainsMap_zero]; rfl
  | succ n ih =>
    refine TensorProduct.ext' fun x h ↦ ?_
    simp only [LinearMap.comp_apply, cochainsCorestrictMap,
      TauCeti.Comodule.Cohomology.cochainsMap_succ, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ[R] (bToU R).hom h) (LinearMap.congr_fun ih x)

noncomputable def borelToUCochainComplexNatTrans :
    TauCeti.Comodule.Cohomology.cochainComplexFunctor R (OB R) ⟶ uCochainComplexTInvFunctor R where
  app M := borelToUCochainComplexMap R M
  naturality {M N} f := by
    ext n z; apply Subtype.ext
    let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n
    let ψM : M →ₗ[R] (resU R).obj M :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let ψN : N →ₗ[R] (resU R).obj N :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    erw [TauCeti.Comodule.Cohomology.cochainComplexFunctor_map, HomologicalComplex.comp_f,
      TauCeti.Comodule.Cohomology.cochainComplexMap_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    refine Eq.trans ?_ (uCochainsMapTHom_fixedMap_val R f n _).symm
    change tAvg R (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj N) n)
        (cochainsCorestrictMap R (bToU R).hom ψN n (TauCeti.Comodule.Cohomology.cochainsMap f n z)) =
      TauCeti.Comodule.Cohomology.cochainsMap ((resU R).map f) n
        (tAvg R (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n)
          (cochainsCorestrictMap R (bToU R).hom ψM n z))
    exact (congrArg (tAvg R (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj N) n))
      (LinearMap.congr_fun (cochainsCorestrictMap_bToU_comp_cochainsMap R f n) z)).trans
      ((congrArg (tAvg R (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj N) n))
        (LinearMap.congr_fun (uCochainsMapTHom_toLinearMap R f n).symm
          (cochainsCorestrictMap R (bToU R).hom ψM n z))).trans
        (((uCochainsMapTHom R f n).map_coactComponent (torusIntegral R)
          (cochainsCorestrictMap R (bToU R).hom ψM n z)).symm.trans
          (LinearMap.congr_fun (uCochainsMapTHom_toLinearMap R f n)
            (tAvg R (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n)
              (cochainsCorestrictMap R (bToU R).hom ψM n z)))))

noncomputable def normUToUCochainComplexNatTrans :
    normUCochainComplexTInvFunctor R ⟶ uCochainComplexTInvFunctor R where
  app M := normUToUCochainComplexMap R M
  naturality {M N} f := by
    ext n x; apply Subtype.ext
    let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R N n
    refine Eq.trans ?_ (uCochainsMapTHom_fixedMap_val R f n _).symm
    exact LinearMap.congr_fun (normUCochainsIncl_comp_map R f n) x.1

lemma fixedMap_shortExact {A B C : Type u}
    [AddCommGroup A] [Module R A] [TauCeti.Comodule R (OT R) A]
    [AddCommGroup B] [Module R B] [TauCeti.Comodule R (OT R) B]
    [AddCommGroup C] [Module R C] [TauCeti.Comodule R (OT R) C]
    (p : TauCeti.Comodule.Hom R (OT R) A B) (q : TauCeti.Comodule.Hom R (OT R) B C)
    (hp : Function.Injective p) (hpq : Function.Exact p q) (hq : Function.Surjective q) :
    (ShortComplex.mk (ModuleCat.ofHom p.fixedMap) (ModuleCat.ofHom q.fixedMap) (by
      apply ModuleCat.hom_ext; ext x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
      exact (TauCeti.Comodule.Hom.fixedMap_apply q _).trans
        ((congrArg q (TauCeti.Comodule.Hom.fixedMap_apply p x)).trans
          ((hpq (p x.1)).mpr ⟨x.1, rfl⟩)))).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro b; constructor
    · intro hb
      have hb' : q b.1 = 0 := (TauCeti.Comodule.Hom.fixedMap_apply q b).symm.trans
        (congrArg Subtype.val hb)
      obtain ⟨a, ha⟩ := (hpq b.1).mp hb'
      exact fixedMap_exact_of_surj R p b ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      exact (TauCeti.Comodule.Hom.fixedMap_apply q _).trans
        ((congrArg q (TauCeti.Comodule.Hom.fixedMap_apply p a)).trans
          ((hpq (p a.1)).mpr ⟨a.1, rfl⟩))
  · intro a₁ a₂ ha
    exact Subtype.ext (hp ((TauCeti.Comodule.Hom.fixedMap_apply p a₁).symm.trans
      ((congrArg Subtype.val ha).trans (TauCeti.Comodule.Hom.fixedMap_apply p a₂))))
  · intro c; obtain ⟨b, hb⟩ := hq c.1; exact fixedMap_exact_of_surj R q c ⟨b, hb⟩

lemma shortExact_of_degreewise_shortExact
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ))
    (hS : ∀ n : ℕ, (S.map (HomologicalComplex.eval _ _ n)).ShortExact) :
    S.ShortExact := by
  have hi : Limits.IsLimit (Limits.KernelFork.ofι S.f S.zero) :=
    HomologicalComplex.isLimitOfEval _ _ fun n ↦
      { lift := fun s ↦ (hS n).fIsKernel.lift
          (Limits.KernelFork.ofι (s.π.app Limits.WalkingParallelPair.zero) (by
            have h := s.w Limits.WalkingParallelPairHom.left
            have h' := s.w Limits.WalkingParallelPairHom.right
            simp at h h'; dsimp; rw [h, ← h']))
        fac := fun s j ↦ by
          cases j with
          | zero =>
            exact (hS n).fIsKernel.fac (Limits.KernelFork.ofι _ _) Limits.WalkingParallelPair.zero
          | one =>
            have h := s.w Limits.WalkingParallelPairHom.left
            have h' := s.w Limits.WalkingParallelPairHom.right
            simp at h h'
            have hfac := (hS n).fIsKernel.fac (Limits.KernelFork.ofι
              (s.π.app Limits.WalkingParallelPair.zero) (by dsimp; rw [h, ← h']))
              Limits.WalkingParallelPair.zero
            dsimp at hfac ⊢; rw [← Category.assoc, hfac, ← h]
        uniq := fun s m hm ↦ (hS n).fIsKernel.uniq (Limits.KernelFork.ofι _ _) m fun j ↦ by
          cases j with
          | zero => exact hm Limits.WalkingParallelPair.zero
          | one => dsimp; simp [← hm Limits.WalkingParallelPair.zero] }
  have hp : Limits.IsColimit (Limits.CokernelCofork.ofπ S.g S.zero) :=
    HomologicalComplex.isColimitOfEval _ _ fun n ↦
      { desc := fun s ↦ (hS n).gIsCokernel.desc
          (Limits.CokernelCofork.ofπ (s.ι.app Limits.WalkingParallelPair.one) (by
            have h := s.w Limits.WalkingParallelPairHom.left
            have h' := s.w Limits.WalkingParallelPairHom.right
            simp at h h'; dsimp; rw [h, ← h']))
        fac := fun s j ↦ by
          cases j with
          | zero =>
            have h := s.w Limits.WalkingParallelPairHom.left
            have h' := s.w Limits.WalkingParallelPairHom.right
            simp at h h'
            have hfac := (hS n).gIsCokernel.fac (Limits.CokernelCofork.ofπ
              (s.ι.app Limits.WalkingParallelPair.one) (by dsimp; rw [h, ← h']))
              Limits.WalkingParallelPair.one
            dsimp at hfac ⊢; rw [Category.assoc, hfac, h]
          | one =>
            exact (hS n).gIsCokernel.fac (Limits.CokernelCofork.ofπ _ _) Limits.WalkingParallelPair.one
        uniq := fun s m hm ↦ (hS n).gIsCokernel.uniq (Limits.CokernelCofork.ofπ _ _) m fun j ↦ by
          cases j with
          | zero => dsimp; simp [← hm Limits.WalkingParallelPair.one]
          | one => exact hm Limits.WalkingParallelPair.one }
  let Z : CochainComplex (ModuleCat.{u} R) ℕ :=
    CochainComplex.of (fun _ ↦ ModuleCat.of R PUnit) (fun _ ↦ 0) (fun _ ↦ rfl)
  have hZ : Limits.IsZero Z := by
    rw [Limits.IsZero.iff_id_eq_zero]; ext n
  let f' := hi.lift (Limits.KernelFork.ofι S.f S.zero)
  have hf' : f' = 𝟙 _ := by apply Limits.Fork.IsLimit.hom_ext hi; simp [f']
  let g' := hp.desc (Limits.CokernelCofork.ofπ S.g S.zero)
  have hg' : g' = 𝟙 _ := by apply Limits.Cofork.IsColimit.hom_ext hp; simp [g']
  have wπ : f' ≫ (0 : S.X₁ ⟶ Z) = 0 := Limits.comp_zero
  have wι : (0 : Z ⟶ S.X₃) ≫ g' = 0 := Limits.zero_comp
  have hπ : Limits.IsColimit (Limits.CokernelCofork.ofπ (0 : S.X₁ ⟶ Z) wπ) :=
    Limits.CokernelCofork.IsColimit.ofEpiOfIsZero _ (by rw [hf']; infer_instance) hZ
  have hι : Limits.IsLimit (Limits.KernelFork.ofι (0 : Z ⟶ S.X₃) wι) :=
    Limits.KernelFork.IsLimit.ofMonoOfIsZero _ (by rw [hg']; dsimp; infer_instance) hZ
  exact
    { exact := ⟨⟨⟨S.X₁, Z, S.f, 0, S.zero, hi, Limits.comp_zero, hπ⟩,
        ⟨S.X₃, Z, S.g, 0, S.zero, hp, Limits.zero_comp, hι⟩, Iso.refl Z, by simp [S.zero]⟩, hZ⟩
      mono_f := HomologicalComplex.mono_of_mono_f _ fun n ↦ (hS n).mono_f
      epi_g := HomologicalComplex.epi_of_epi_f _ fun n ↦ (hS n).epi_g }

end BorelNormComparisonHelper

end RationalGL2
