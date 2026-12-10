module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.MulByEtale
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CyclotomicRootCover
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category

/-!
# Connected Finite Étale Splitting of `A[(ℓ^2)^s]` and `ζ_{ℓ^s}`

Constructs a single connected finite étale cover `P : FiniteEtaleScheme S` splitting both
`A[(ℓ^2)^s]` and a primitive `ℓ^s`-th root of unity `ζ` (`eval ζ (cyclotomic (ℓ^s) _) = 0`), via
`PreGaloisCategory.exists_galois_representative` applied to `A[(ℓ^2)^s] ×_S Z`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Polynomial
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- The subgroup of `m`-torsion global sections of an abelian scheme `A / S`. -/
def torsionSections {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver] (m : ℕ) :
    Subgroup (𝟙_ (Over S) ⟶ A.toOver) where
  carrier := {y | y ^ m = 1}
  mul_mem' {x y} hx hy := by
    change (x * y) ^ m = 1
    rw [mul_pow, hx, hy, one_mul]
  one_mem' := one_pow m
  inv_mem' {x} hx := by
    change x⁻¹ ^ m = 1
    rw [inv_pow, hx, inv_one]

/-- Identification of `(torsionFiniteEtale A hm).obj` with the pullback `A[m]` over `S`. -/
def torsionFiniteEtaleObjIso {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤))) :
    (torsionFiniteEtale A hm).obj ≅ Over.mk (pullback.snd (mulByOver A m).left A.zeroSection) :=
  eqToIso (by
    have : IsFinite (mulByOver A m).left := isFinite_mulByOver A hm
    have : Etale (mulByOver A m).left := etale_mulByOver A hm
    unfold torsionFiniteEtale
    exact FiniteEtaleScheme.ofHom_obj _)

/-- Equivalence between morphisms `P ⟶ torsionFiniteEtale A hm` in `FiniteEtaleScheme S` and
`m`-torsion sections of `A.baseChange P.obj.hom`. -/
def homTorsionEquivSections {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤))) (P : FiniteEtaleScheme S) :
    (P ⟶ torsionFiniteEtale A hm) ≃ torsionSections (A.baseChange P.obj.hom) m := by
  let S' := P.obj.left
  let π := P.obj.hom
  let A' := A.baseChange π
  let eT := torsionFiniteEtaleObjIso A hm
  have hzero : A'.zeroSection ≫ pullback.fst A.toOver.hom π = π ≫ A.zeroSection := by
    have h := congrArg (· ≫ pullback.fst A.toOver.hom π) (AbelianScheme.zeroSection_baseChange A π)
    exact h.trans (pullback.lift_fst _ _ _)
  have h1 : ∀ y : 𝟙_ (Over S') ⟶ A'.toOver,
      (y ^ m).left = y.left ≫ (mulByOver A' m).left := fun y ↦ by
    have h : y ^ m = y ≫ mulByOver A' m := by
      let ψ : (A'.toOver ⟶ A'.toOver) →* (𝟙_ (Over S') ⟶ A'.toOver) :=
        { toFun := fun u ↦ y ≫ u
          map_one' := MonObj.comp_one _
          map_mul' := fun u v ↦ MonObj.comp_mul _ u v }
      have hid : ψ (𝟙 A'.toOver) = y := by dsimp [ψ]; exact Category.comp_id _
      rw [← hid, ← ψ.map_pow]; rfl
    rw [h, Over.comp_left]
  have hone : (1 : 𝟙_ (Over S') ⟶ A'.toOver).left = A'.zeroSection := by
    rw [Hom.one_def, Over.comp_left, toUnit_unique (toUnit (𝟙_ (Over S'))) (𝟙 _),
      Over.id_left, Category.id_comp]
  refine
    { toFun := fun f ↦ by
        let f' : P.obj ⟶ Over.mk (pullback.snd (mulByOver A m).left A.zeroSection) :=
          f.hom ≫ eT.hom
        let sA : S' ⟶ A.toScheme := f'.left ≫ pullback.fst (mulByOver A m).left A.zeroSection
        have hsA : sA ≫ A.toOver.hom = π := by
          calc sA ≫ A.toOver.hom
              = f'.left ≫ (pullback.fst (mulByOver A m).left A.zeroSection ≫
                  (mulByOver A m).left) ≫ A.toOver.hom := by
                    dsimp [sA]; rw [Category.assoc, Category.assoc, Over.w (mulByOver A m)]
            _ = f'.left ≫ (pullback.snd (mulByOver A m).left A.zeroSection ≫
                  A.zeroSection) ≫ A.toOver.hom := by rw [pullback.condition]
            _ = f'.left ≫ pullback.snd (mulByOver A m).left A.zeroSection := by
                  rw [Category.assoc, AbelianScheme.zeroSection_comp_toOver_hom, Category.comp_id]
            _ = π := Over.w f'
        let y : 𝟙_ (Over S') ⟶ A'.toOver :=
          Over.homMk (pullback.lift sA (𝟙 S') (hsA.trans (Category.id_comp _).symm))
            ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)
        refine ⟨y, ?_⟩
        apply Over.OverMorphism.ext
        rw [h1 y, hone]
        apply pullback.hom_ext
        · have hfst : y.left ≫ pullback.fst A.toOver.hom π = sA := pullback.lift_fst _ _ _
          exact (Category.assoc _ _ _).trans <|
            (congrArg (y.left ≫ ·) (mulByOver_baseChange_comm A π m)).trans <|
            (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) hfst).trans <|
            (Category.assoc _ _ _).trans <|
            (congrArg (f'.left ≫ ·) pullback.condition).trans <|
            (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) (Over.w f')).trans hzero.symm
        · exact (Category.assoc _ _ _).trans
            ((congrArg (y.left ≫ ·) (Over.w (mulByOver A' m))).trans
              ((Over.w y).trans (AbelianScheme.zeroSection_comp_toOver_hom A').symm))
      invFun := fun ⟨y, hy⟩ ↦ by
        have hcond : (y.left ≫ pullback.fst A.toOver.hom π) ≫ (mulByOver A m).left =
            π ≫ A.zeroSection :=
          (Category.assoc _ _ _).trans <|
            (congrArg (y.left ≫ ·) (mulByOver_baseChange_comm A π m).symm).trans <|
              (Category.assoc _ _ _).symm.trans <| by rw [← h1 y, hy, hone]; exact hzero
        let g : P.obj ⟶ Over.mk (pullback.snd (mulByOver A m).left A.zeroSection) :=
          Over.homMk (pullback.lift (y.left ≫ pullback.fst A.toOver.hom π) π hcond)
            (pullback.lift_snd _ _ _)
        exact ObjectProperty.homMk (g ≫ eT.inv)
      left_inv := fun f ↦ by
        apply ObjectProperty.hom_ext
        rw [← cancel_mono eT.hom]
        refine (Category.assoc _ eT.inv eT.hom).trans ?_
        rw [Iso.inv_hom_id, Category.comp_id]
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · change pullback.lift _ _ _ ≫ pullback.fst (mulByOver A m).left A.zeroSection =
            (f.hom ≫ eT.hom).left ≫ pullback.fst (mulByOver A m).left A.zeroSection
          rw [pullback.lift_fst]
          exact pullback.lift_fst _ _ _
        · change pullback.lift _ _ _ ≫ pullback.snd (mulByOver A m).left A.zeroSection =
            (f.hom ≫ eT.hom).left ≫ pullback.snd (mulByOver A m).left A.zeroSection
          rw [pullback.lift_snd]
          exact (Over.w (f.hom ≫ eT.hom)).symm
      right_inv := fun ⟨y, hy⟩ ↦ by
        apply Subtype.ext
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · change (pullback.lift _ _ _ ≫ pullback.fst A.toOver.hom π) =
            y.left ≫ pullback.fst A.toOver.hom π
          rw [pullback.lift_fst]
          have hinv (g : P.obj ⟶ Over.mk (pullback.snd (mulByOver A m).left A.zeroSection)) :
              (g ≫ eT.inv ≫ eT.hom).left = g.left := by rw [Iso.inv_hom_id, Category.comp_id]
          change ((Over.homMk _ _ ≫ eT.inv).left ≫ eT.hom.left) ≫ _ = _
          rw [← Over.comp_left, Category.assoc, hinv]
          exact pullback.lift_fst _ _ _
        · exact (pullback.lift_snd _ _ _).trans (Over.w y).symm }

/-- Connected finite étale splitting data for `A[(ℓ^2)^s]` and `ζ_{ℓ^s}` over a connected base `S`. -/
structure SplitTorsionCover {S : Scheme.{0}} [ConnectedSpace S]
    (A : AbelianScheme S) [IsCommMonObj A.toOver] (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (ℓ s : ℕ) where
  P : FiniteEtaleScheme S
  instConnected : PreGaloisCategory.IsConnected P
  ζ : Γ(P.obj.left, ⊤)ˣ
  hζ : eval (ζ : Γ(P.obj.left, ⊤)) (cyclotomic (ℓ ^ s) Γ(P.obj.left, ⊤)) = 0
  hcard : Nat.card (torsionSections (A.baseChange P.obj.hom) (ℓ ^ s)) = (ℓ ^ 2) ^ (s * g)
  hroot : ∀ y : torsionSections (A.baseChange P.obj.hom) (ℓ ^ s),
    ∃ z : torsionSections (A.baseChange P.obj.hom) ((ℓ ^ 2) ^ s), z.1 ^ (ℓ ^ s) = y.1
  Ω : Type
  instField : Field Ω
  instAlgClosed : IsAlgClosed Ω
  x' : Spec (.of Ω) ⟶ P.obj.left
  hinj : Function.Injective (fun y : torsionSections (A.baseChange P.obj.hom) (ℓ ^ s) ↦
    x' ≫ y.1.left)

attribute [instance] SplitTorsionCover.instConnected SplitTorsionCover.instField
  SplitTorsionCover.instAlgClosed

/-- Existence of a connected finite étale cover splitting `A[(ℓ^2)^s]` and `ζ_{ℓ^s}` over any
connected scheme `S` with prime `ℓ` invertible and `1 ≤ s`. -/
theorem exists_splitTorsionCover {S : Scheme.{0}} [ConnectedSpace S]
    (A : AbelianScheme S) [IsCommMonObj A.toOver] (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓu : IsUnit (ℓ : Γ(S, ⊤))) {s : ℕ} (hs : 1 ≤ s) :
    Nonempty (SplitTorsionCover A g ℓ s) := by
  have hℓpos : 0 < ℓ := hℓ.pos
  have hℓs : IsUnit ((ℓ ^ s : ℕ) : Γ(S, ⊤)) := by rw [Nat.cast_pow]; exact hℓu.pow _
  have hℓ2s : IsUnit (((ℓ ^ 2) ^ s : ℕ) : Γ(S, ⊤)) := by
    rw [← pow_mul, Nat.cast_pow]; exact hℓu.pow _
  let T₄ := torsionFiniteEtale A hℓ2s
  let T₂ := torsionFiniteEtale A hℓs
  let Z := primeRootOfUnityCover S hℓ hℓu hs
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  let Ω := AlgebraicClosure (IsLocalRing.ResidueField (S.presheaf.stalk s₀))
  let x : Spec (.of Ω) ⟶ S := S.fromSpecAlgebraicClosure s₀
  let F := FiniteEtaleScheme.fiber x
  obtain ⟨P, p, hGal, hbij⟩ := PreGaloisCategory.exists_galois_representative F (T₄ ⨯ Z)
  have hConn : PreGaloisCategory.IsConnected P := hGal.toIsConnected
  have hZ_surj : Surjective Z.obj.hom := by
    change Surjective (pullback.snd (primeRootOfUnitySpecCover Γ(S, ⊤) hℓ hℓu hs).obj.hom S.toSpecΓ)
    infer_instance
  have hZ_ne : Nonempty (F.obj Z) := by
    have hpos : 0 < Nat.card (F.obj Z) := by
      rw [FiniteEtaleScheme.natCard_fiber_obj]
      exact lt_of_lt_of_le Nat.zero_lt_one
        ((Scheme.Hom.one_le_finrank_iff_surjective Z.obj.hom).mpr hZ_surj (x default))
    exact Nat.card_pos_iff.mp hpos |>.1
  have hT4_card : Nat.card (F.obj T₄) = ((ℓ ^ 2) ^ s) ^ (2 * g) := by
    rw [FiniteEtaleScheme.natCard_fiber_obj]
    exact finrank_torsionFiniteEtale A hℓ2s (x default)
  have hT2_card : Nat.card (F.obj T₂) = (ℓ ^ s) ^ (2 * g) := by
    rw [FiniteEtaleScheme.natCard_fiber_obj]
    exact finrank_torsionFiniteEtale A hℓs (x default)
  have hT4_ne : Nonempty (F.obj T₄) :=
    (Nat.card_pos_iff.mp (by rw [hT4_card]; positivity)).1
  let pairF (y : F.obj T₄) (z : F.obj Z) : F.obj (T₄ ⨯ Z) :=
    (PreservesLimitPair.iso F T₄ Z).inv
      (prod.lift (FintypeCat.homMk (X := FintypeCat.of PUnit) fun _ ↦ y)
        (FintypeCat.homMk (X := FintypeCat.of PUnit) fun _ ↦ z) PUnit.unit)
  obtain ⟨f₀, _⟩ := hbij.surjective (pairF hT4_ne.some hZ_ne.some)
  obtain ⟨ζ, hζ⟩ := exists_primeRootOfUnity_of_hom hℓ hℓu hs (f₀ ≫ prod.snd)
  have hev4_bij : Function.Bijective (fun f : P ⟶ T₄ ↦ F.map f p) := by
    refine ⟨PreGaloisCategory.evaluation_injective_of_isConnected F P T₄ p, fun y ↦ ?_⟩
    obtain ⟨f, hf⟩ := hbij.surjective (pairF y hZ_ne.some)
    refine ⟨f ≫ prod.fst, ?_⟩
    have hfst : F.map (prod.fst : T₄ ⨯ Z ⟶ T₄) (pairF y hZ_ne.some) = y := by
      dsimp only [pairF]
      have h1 : (PreservesLimitPair.iso F T₄ Z).inv ≫ F.map (prod.fst : T₄ ⨯ Z ⟶ T₄) =
          prod.fst := PreservesLimitPair.iso_inv_fst F T₄ Z
      calc F.map (prod.fst : T₄ ⨯ Z ⟶ T₄) ((PreservesLimitPair.iso F T₄ Z).inv _)
          = ((PreservesLimitPair.iso F T₄ Z).inv ≫ F.map (prod.fst : T₄ ⨯ Z ⟶ T₄)) _ := rfl
        _ = (prod.lift (FintypeCat.homMk (X := FintypeCat.of PUnit) fun _ ↦ y)
              (FintypeCat.homMk (X := FintypeCat.of PUnit) fun _ ↦ hZ_ne.some) ≫ prod.fst)
              PUnit.unit := by rw [h1]; rfl
        _ = y := by rw [prod.lift_fst]; rfl
    dsimp only at hf ⊢
    rw [F.map_comp, FintypeCat.comp_apply, hf, hfst]
  have hev2_inj : Function.Injective (fun f : P ⟶ T₂ ↦ F.map f p) :=
    PreGaloisCategory.evaluation_injective_of_isConnected F P T₂ p
  let A' := A.baseChange P.obj.hom
  let G₄ := torsionSections A' ((ℓ ^ 2) ^ s)
  let G₂ := torsionSections A' (ℓ ^ s)
  have hG4_card : Nat.card G₄ = ((ℓ ^ 2) ^ s) ^ (2 * g) := by
    rw [Nat.card_congr (homTorsionEquivSections A hℓ2s P).symm,
      Nat.card_congr (Equiv.ofBijective _ hev4_bij), hT4_card]
  have : Finite G₄ := (Nat.card_pos_iff.mp (by rw [hG4_card]; positivity)).2
  have hG2_le : Nat.card G₂ ≤ (ℓ ^ s) ^ (2 * g) := by
    rw [Nat.card_congr (homTorsionEquivSections A hℓs P).symm, ← hT2_card]
    exact Nat.card_le_card_of_injective _ hev2_inj
  have : Finite G₂ := Finite.of_injective _
    (hev2_inj.comp (homTorsionEquivSections A hℓs P).symm.injective)
  let φ : G₄ →* G₂ :=
    { toFun := fun z ↦ ⟨z.1 ^ (ℓ ^ s), by
        change (z.1 ^ (ℓ ^ s)) ^ (ℓ ^ s) = 1
        rw [← pow_mul, ← mul_pow, ← sq]; exact z.2⟩
      map_one' := Subtype.ext (one_pow _)
      map_mul' := fun a b ↦ Subtype.ext (mul_pow _ _ _) }
  have hker_le : Nat.card φ.ker ≤ Nat.card G₂ := by
    refine Nat.card_le_card_of_injective (fun z : φ.ker ↦ (⟨z.1.1, by
      exact congrArg Subtype.val z.2⟩ : G₂)) fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : G₂ → _) h))
  have hrange_le : Nat.card φ.range ≤ Nat.card G₂ :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hprod : Nat.card G₄ = Nat.card φ.ker * Nat.card φ.range := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker |>.trans (mul_comm _ _)
  have hsq : ((ℓ ^ s) ^ (2 * g)) ^ 2 = ((ℓ ^ 2) ^ s) ^ (2 * g) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hG2_ge : (ℓ ^ s) ^ (2 * g) ≤ Nat.card G₂ := by
    by_contra hlt
    have h1 : Nat.card G₄ < ((ℓ ^ s) ^ (2 * g)) ^ 2 := by
      rw [hprod, sq]
      exact lt_of_le_of_lt (Nat.mul_le_mul hker_le hrange_le)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge hlt) (Nat.lt_of_not_ge hlt))
    omega
  have hG2_eq : Nat.card G₂ = (ℓ ^ s) ^ (2 * g) := le_antisymm hG2_le hG2_ge
  have hrange_eq : Nat.card φ.range = Nat.card G₂ := by
    refine le_antisymm hrange_le (by_contra fun hlt ↦ ?_)
    have h1 : Nat.card G₄ < Nat.card G₂ * Nat.card G₂ := by
      rw [hprod]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hker_le)
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hlt) (by rw [hG2_eq]; positivity))
    rw [hG4_card, hG2_eq, ← sq, hsq] at h1
    exact lt_irrefl _ h1
  have hφ_surj : Function.Surjective φ := by
    let _ : Fintype G₂ := Fintype.ofFinite G₂
    let _ : Fintype φ.range := Fintype.ofFinite φ.range
    have htop : φ.range = ⊤ := Subgroup.eq_top_of_card_eq φ.range (by
      simpa only [Nat.card_eq_fintype_card] using hrange_eq)
    intro y
    have hy : y ∈ φ.range := htop ▸ Subgroup.mem_top y
    exact hy
  let x'Over : Over.mk x ⟶ P.obj := (FiniteEtaleScheme.fiberCompInclIso x).hom.app P p
  let eT2 := torsionFiniteEtaleObjIso A hℓs
  have hinj : Function.Injective (fun y : G₂ ↦ x'Over.left ≫ y.1.left) := by
    intro y₁ y₂ hxy
    apply (homTorsionEquivSections A hℓs P).symm.injective
    apply hev2_inj
    apply (mono_iff_injective ((FiniteEtaleScheme.fiberCompInclIso x).hom.app T₂)).mp inferInstance
    have hnat (f : P ⟶ T₂) :
        (FiniteEtaleScheme.fiberCompInclIso x).hom.app T₂ (F.map f p) = x'Over ≫ f.hom := by
      simpa [x'Over] using
        NatTrans.naturality_apply (FiniteEtaleScheme.fiberCompInclIso x).hom f p
    rw [hnat, hnat, ← cancel_mono eT2.hom]
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, Category.assoc]
      have hfst (y : G₂) :
          (x'Over ≫ ((homTorsionEquivSections A hℓs P).symm y).hom ≫ eT2.hom).left ≫
            pullback.fst (mulByOver A (ℓ ^ s)).left A.zeroSection =
          (x'Over.left ≫ y.1.left) ≫ pullback.fst A.toOver.hom P.obj.hom := by
        have h0 : (((homTorsionEquivSections A hℓs P).symm y).hom ≫ eT2.hom).left ≫
            pullback.fst (mulByOver A (ℓ ^ s)).left A.zeroSection =
            y.1.left ≫ pullback.fst A.toOver.hom P.obj.hom := by
          simp [homTorsionEquivSections, eT2]
        exact (by simp only [Over.comp_left, Category.assoc] :
          (x'Over ≫ ((homTorsionEquivSections A hℓs P).symm y).hom ≫ eT2.hom).left ≫ _ =
            x'Over.left ≫ ((((homTorsionEquivSections A hℓs P).symm y).hom ≫ eT2.hom).left ≫ _)).trans
          ((congrArg (x'Over.left ≫ ·) h0).trans (Category.assoc _ _ _).symm)
      exact (hfst y₁).trans ((congrArg (· ≫ _) hxy).trans (hfst y₂).symm)
    · have hsnd (y : G₂) :
          (x'Over ≫ ((homTorsionEquivSections A hℓs P).symm y).hom ≫ eT2.hom).left ≫
            pullback.snd (mulByOver A (ℓ ^ s)).left A.zeroSection = x'Over.left ≫ P.obj.hom := by
        rw [Over.comp_left, Category.assoc]
        exact congrArg (x'Over.left ≫ ·)
          (Over.w (((homTorsionEquivSections A hℓs P).symm y).hom ≫ eT2.hom))
      exact (hsnd y₁).trans (hsnd y₂).symm
  refine ⟨⟨P, hConn, ζ, hζ, ?_, fun y ↦ ?_, Ω, inferInstance, inferInstance, x'Over.left, hinj⟩⟩
  · rw [hG2_eq, ← pow_mul, ← pow_mul]; congr 1; ring
  · obtain ⟨z, hz⟩ := hφ_surj y
    exact ⟨z, congrArg Subtype.val hz⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
