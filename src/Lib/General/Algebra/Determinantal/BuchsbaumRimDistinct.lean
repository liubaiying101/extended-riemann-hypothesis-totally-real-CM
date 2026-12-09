module

public import Lib.General.Algebra.Determinantal.BuchsbaumRimComplex

/-!
# Distinct-Index Buchsbaum–Rim Subcomplex `R(det(φ))'`

Constructs the distinct-index subcomplex `barBRDistinctSubcomplex φ` (`BS2_selfcontained_lead.md`
§7.5, L754–757) for `φ : (ι → W) →ₗ[R] V`, together with:
* `barBRDistinctInclusion`: canonical chain map `R(det(φ))' ⟶ R(det(φ))`;
* `barBRComplexToDistinct`: functorial chain map `R(det(φ')) ⟶ R(det(φ))'` for
  `φ' : (ι → R) →ₗ[R] V` and `j : R →ₗ[R] W` with `φ ∘ Pi.map j = φ'`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

universe u

section DistinctSubcomplex

variable {R W V : Type u} [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] {ι : Type} [DecidableEq ι]

/-- Restriction of `extAct` to `exteriorPowerDistinct`. -/
noncomputable def extActDistinct (φ : (ι → W) →ₗ[R] V) (s : Fin 2) (k : ℕ) :
    ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R]
      (exteriorPowerDistinct R ι W (k + (s.val + 1)) →ₗ[R] exteriorPowerDistinct R ι W k) where
  toFun α := (extAct φ s k α).restrict (fun _ hx => extAct_mem_distinct R ι W φ s k α hx)
  map_add' α β := LinearMap.ext fun x => Subtype.ext <| by
    change extAct φ s k (α + β) x.1 = extAct φ s k α x.1 + extAct φ s k β x.1
    rw [map_add, LinearMap.add_apply]
  map_smul' c α := LinearMap.ext fun x => Subtype.ext <| by
    change extAct φ s k (c • α) x.1 = c • extAct φ s k α x.1
    rw [map_smul, LinearMap.smul_apply]

/-- Objects of the distinct-index subcomplex `R(det(φ))'` (`BS2` L754–757). -/
noncomputable abbrev barBRDistinctObj (R V : Type u) (ι : Type) [DecidableEq ι] (W : Type u)
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] :
    ℕ → ModuleCat.{u} R :=
  barBRObjGen R V (fun k => ModuleCat.of R (exteriorPowerDistinct R ι W k))

/-- Differentials of `R(det(φ))'`. -/
noncomputable def barBRDistinctDiff (φ : (ι → W) →ₗ[R] V) :
    ∀ q : ℕ, barBRDistinctObj R V ι W (q + 1) ⟶ barBRDistinctObj R V ι W q :=
  barBRDiffGen (fun k => ModuleCat.of R (exteriorPowerDistinct R ι W k))
    (extActDistinct φ) ((exteriorPower.map 2 φ).comp (exteriorPowerDistinct R ι W 2).subtype)

theorem barBRDistinctDiff_comp (φ : (ι → W) →ₗ[R] V)
    [Subsingleton (⋀[R]^3 V)] [Subsingleton (⋀[R]^3 (Module.Dual R V))] (q : ℕ) :
    barBRDistinctDiff φ (q + 1) ≫ barBRDistinctDiff φ q = 0 :=
  barBRDiffGen_comp (fun k => ModuleCat.of R (exteriorPowerDistinct R ι W k)) (extActDistinct φ) _
    (fun k α β y => Subtype.ext (extAct_zero_comp_zero φ k α β y.1))
    (fun s t hst k α β y => Subtype.ext (extAct_comp_eq_zero_of_three_le φ s t hst k α β y.1))
    (fun s α y => exteriorPower_map_two_comp_extAct φ s α y.1) q

/-- The distinct-index Buchsbaum–Rim subcomplex `R(det(φ))'` (`BS2` L754–757). -/
noncomputable def barBRDistinctSubcomplex (φ : (ι → W) →ₗ[R] V)
    [Subsingleton (⋀[R]^3 V)] [Subsingleton (⋀[R]^3 (Module.Dual R V))] :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (barBRDistinctObj R V ι W) (barBRDistinctDiff φ) (barBRDistinctDiff_comp φ)

/-- Component map of the canonical inclusion `R(det(φ))' ↪ R(det(φ))`. -/
noncomputable def barBRDistinctInclusionMap (R V : Type u) (ι : Type) [DecidableEq ι] (W : Type u)
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] :
    ∀ q : ℕ, barBRDistinctObj R V ι W q ⟶ barBRObj R V (ι → W) q
  | 0 => 𝟙 _
  | _ + 1 => ModuleCat.ofHom <| LinearMap.pi fun s =>
      (TensorProduct.map LinearMap.id (exteriorPowerDistinct R ι W (barWeight2 s)).subtype).comp
        (LinearMap.proj s)

private theorem tensorMap_eq_cast {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (M N : ℕ → ModuleCat.{u} R) (f : ∀ k : ℕ, M k →ₗ[R] N k)
    (g : A →ₗ[R] B) {a b : ℕ} (h : a = b) (x : A ⊗[R] M a) :
    TensorProduct.map LinearMap.id (f b)
        (TensorProduct.map g (h ▸ (LinearMap.id : M a →ₗ[R] M a)) x) =
      TensorProduct.map g (h ▸ (LinearMap.id : N a →ₗ[R] N a))
        (TensorProduct.map LinearMap.id (f a) x) := by
  subst h
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem barBRRightMapGen_tmul
    (M : ℕ → ModuleCat.{u} R)
    (actM : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R]
      (M (k + (s.val + 1)) →ₗ[R] M k))
    (n : ℕ) (s : Fin (n + 1) → Fin 2)
    (b : barWordMod R V n (Fin.init s))
    (α : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V))
    (m : M (barWeight2 (Fin.init s) + ((s (Fin.last n)).val + 1))) :
    barBRRightMapGen M actM n s ((b ⊗ₜ[R] α) ⊗ₜ[R] m) =
      ((-1 : R) ^ (n + 1)) •
        (b ⊗ₜ[R] actM (s (Fin.last n)) (barWeight2 (Fin.init s)) α m) := by
  dsimp only [barBRRightMapGen, barWeight2]
  have hassoc :
      (TensorProduct.assoc R (barWordMod R V n (Fin.init s))
        (⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V))
        (M (barWeight2 (Fin.init s) + ((s (Fin.last n)).val + 1))))
        ((b ⊗ₜ[R] α) ⊗ₜ[R] m) = b ⊗ₜ[R] (α ⊗ₜ[R] m) :=
    TensorProduct.assoc_tmul b α m
  change ((-1 : R) ^ (n + 1)) •
      (TensorProduct.map (LinearMap.id : barWordMod R V n (Fin.init s) →ₗ[R] _)
        (TensorProduct.lift (actM (s (Fin.last n)) (barWeight2 (Fin.init s))))
        ((TensorProduct.assoc R (barWordMod R V n (Fin.init s))
          (⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V))
          (M (barWeight2 (Fin.init s) + ((s (Fin.last n)).val + 1))))
          ((b ⊗ₜ[R] α) ⊗ₜ[R] m))) = _
  rw [hassoc]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul]

private theorem barBRRightMapGen_comm_map
    (M N : ℕ → ModuleCat.{u} R)
    (actM : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R]
      (M (k + (s.val + 1)) →ₗ[R] M k))
    (actN : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R]
      (N (k + (s.val + 1)) →ₗ[R] N k))
    (f : ∀ k : ℕ, M k →ₗ[R] N k)
    (hf_act : ∀ (s : Fin 2) (k : ℕ) (α : ⋀[R]^(s.val + 1) (Module.Dual R V))
      (x : M (k + (s.val + 1))), f k (actM s k α x) = actN s k α (f (k + (s.val + 1)) x))
    (n : ℕ) (s : Fin (n + 1) → Fin 2) :
    (TensorProduct.map LinearMap.id (f (barWeight2 (Fin.init s)))).comp
      (barBRRightMapGen M actM n s) =
      (barBRRightMapGen N actN n s).comp
        (TensorProduct.map LinearMap.id (f (barWeight2 s))) := by
  refine TensorProduct.ext' fun w m => ?_
  let P : ↑(barWordMod R V n (Fin.init s)) ⊗[R]
      ↥(⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R V)) → Prop := fun w =>
    (TensorProduct.map LinearMap.id (f (barWeight2 (Fin.init s))))
        (barBRRightMapGen M actM n s (w ⊗ₜ[R] m)) =
      barBRRightMapGen N actN n s
        ((TensorProduct.map LinearMap.id (f (barWeight2 s))) (w ⊗ₜ[R] m))
  change P w
  refine TensorProduct.inductionOn (motive := P) w ?_ ?_
  · intro b α
    dsimp only [P]
    calc (TensorProduct.map LinearMap.id (f (barWeight2 (Fin.init s))))
            (barBRRightMapGen M actM n s ((b ⊗ₜ[R] α) ⊗ₜ[R] m))
        = (TensorProduct.map LinearMap.id (f (barWeight2 (Fin.init s))))
            (((-1 : R) ^ (n + 1)) •
              (b ⊗ₜ[R] actM (s (Fin.last n)) (barWeight2 (Fin.init s)) α m)) :=
          congrArg _ (barBRRightMapGen_tmul M actM n s b α m)
      _ = ((-1 : R) ^ (n + 1)) •
            (b ⊗ₜ[R] f (barWeight2 (Fin.init s))
              (actM (s (Fin.last n)) (barWeight2 (Fin.init s)) α m)) := by
          rw [map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
      _ = ((-1 : R) ^ (n + 1)) •
            (b ⊗ₜ[R] actN (s (Fin.last n)) (barWeight2 (Fin.init s)) α
              (f (barWeight2 (Fin.init s) + ((s (Fin.last n)).val + 1)) m)) := by
          rw [hf_act (s (Fin.last n)) (barWeight2 (Fin.init s)) α m]
      _ = ((-1 : R) ^ (n + 1)) •
            (b ⊗ₜ[R] actN (s (Fin.last n)) (barWeight2 (Fin.init s)) α (f (barWeight2 s) m)) := rfl
      _ = barBRRightMapGen N actN n s ((b ⊗ₜ[R] α) ⊗ₜ[R] f (barWeight2 s) m) :=
          (barBRRightMapGen_tmul N actN n s b α (f (barWeight2 s) m)).symm
      _ = barBRRightMapGen N actN n s
            ((TensorProduct.map LinearMap.id (f (barWeight2 s))) ((b ⊗ₜ[R] α) ⊗ₜ[R] m)) :=
          congrArg (barBRRightMapGen N actN n s)
            ((TensorProduct.map_tmul
              (LinearMap.id : barWordMod R V (n + 1) s →ₗ[R] _) (f (barWeight2 s))
              (b ⊗ₜ[R] α) m).symm)
  · intro u v hu hv
    dsimp only [P] at hu hv ⊢
    erw [TensorProduct.add_tmul]
    rw [map_add, map_add, map_add, map_add, hu, hv]

private theorem barBRDiffGen_comm_map
    (M N : ℕ → ModuleCat.{u} R)
    (actM : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R]
      (M (k + (s.val + 1)) →ₗ[R] M k))
    (actN : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R V) →ₗ[R]
      (N (k + (s.val + 1)) →ₗ[R] N k))
    (d1M : M 2 →ₗ[R] ⋀[R]^2 V) (d1N : N 2 →ₗ[R] ⋀[R]^2 V)
    (f : ∀ k : ℕ, M k →ₗ[R] N k)
    (hf_act : ∀ (s : Fin 2) (k : ℕ) (α : ⋀[R]^(s.val + 1) (Module.Dual R V))
      (x : M (k + (s.val + 1))), f k (actM s k α x) = actN s k α (f (k + (s.val + 1)) x))
    (hf_d1 : ∀ x : M 2, d1N (f 2 x) = d1M x)
    (q : ℕ) :
    let mapObj : ∀ r : ℕ, barBRObjGen R V M r ⟶ barBRObjGen R V N r := fun
      | 0 => 𝟙 _
      | _ + 1 => ModuleCat.ofHom <| LinearMap.pi fun s =>
          (TensorProduct.map LinearMap.id (f (barWeight2 s))).comp (LinearMap.proj s)
    barBRDiffGen M actM d1M q ≫ mapObj q = mapObj (q + 1) ≫ barBRDiffGen N actN d1N q := by
  intro mapObj
  cases q with
  | zero =>
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [mapObj, ModuleCat.hom_comp, CategoryTheory.Category.comp_id,
      barBRDiffGen, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    let Q : R ⊗[R] ↑(M 2) → Prop := fun z =>
      d1M ((TensorProduct.lid R (M 2)) z) =
        d1N ((TensorProduct.lid R (N 2)) ((TensorProduct.map LinearMap.id (f 2)) z))
    change Q (x Fin.elim0)
    refine TensorProduct.inductionOn (motive := Q) (x Fin.elim0) ?_ ?_
    · intro r m
      simp only [Q, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lid_tmul, map_smul, hf_d1]
    · intro a b ha hb
      simp only [Q, map_add] at ha hb ⊢
      rw [ha, hb]
  | succ n =>
    cases n with
    | zero =>
      refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun t => ?_)
      simp only [mapObj, ModuleCat.hom_comp, barBRDiffGen, ModuleCat.hom_ofHom,
        LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hi : Fin.init s = t := Subsingleton.elim _ _
      cases hi
      exact LinearMap.congr_fun (barBRRightMapGen_comm_map M N actM actN f hf_act 0 s) (x s)
    | succ n =>
      refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun t => ?_)
      simp only [mapObj, ModuleCat.hom_comp, barBRDiffGen, ModuleCat.hom_ofHom,
        LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.proj_apply, map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hw
        · exact tensorMap_eq_cast M N f (barWordDiffComp R V n s t) hw (x s)
        · simp
      · refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hi
        · cases hi
          exact LinearMap.congr_fun
            (barBRRightMapGen_comm_map M N actM actN f hf_act (n + 1) s) (x s)
        · simp

theorem barBRDistinctInclusionMap_comm (φ : (ι → W) →ₗ[R] V) (q : ℕ) :
    barBRDistinctDiff φ q ≫ barBRDistinctInclusionMap R V ι W q =
      barBRDistinctInclusionMap R V ι W (q + 1) ≫ barBRDiff φ q :=
  barBRDiffGen_comm_map
    (fun k => ModuleCat.of R (exteriorPowerDistinct R ι W k))
    (fun k => ModuleCat.of R (⋀[R]^k (ι → W)))
    (extActDistinct φ) (extAct φ)
    ((exteriorPower.map 2 φ).comp (exteriorPowerDistinct R ι W 2).subtype)
    (exteriorPower.map 2 φ)
    (fun k => (exteriorPowerDistinct R ι W k).subtype)
    (fun _ _ _ _ => rfl) (fun _ => rfl) q

/-- Canonical chain map `R(det(φ))' ⟶ R(det(φ))` (`BS2` L756). -/
noncomputable def barBRDistinctInclusion (φ : (ι → W) →ₗ[R] V)
    [Subsingleton (⋀[R]^3 V)] [Subsingleton (⋀[R]^3 (Module.Dual R V))] :
    barBRDistinctSubcomplex φ ⟶ barBRComplex φ :=
  ChainComplex.ofHom (barBRDistinctInclusionMap R V ι W)
    (fun q => by simp [barBRComplex, barBRDistinctSubcomplex, barBRDistinctInclusionMap_comm])

/-- Component map of `R(det(φ')) ⟶ R(det(φ))'` induced by `j : R →ₗ[R] W` (`BS2` L757). -/
noncomputable def barBRComplexToDistinctMap [Fintype ι] (j : R →ₗ[R] W) :
    ∀ q : ℕ, barBRObj R V (ι → R) q ⟶ barBRDistinctObj R V ι W q
  | 0 => 𝟙 _
  | _ + 1 => ModuleCat.ofHom <| LinearMap.pi fun s =>
      let g : (ι → R) →ₗ[R] (ι → W) := LinearMap.pi fun i => j.comp (LinearMap.proj i)
      let f := (exteriorPower.map (barWeight2 s) g).codRestrict
        (exteriorPowerDistinct R ι W (barWeight2 s))
        (exteriorPower_map_pi_mem_distinct R ι W j (barWeight2 s))
      (TensorProduct.map LinearMap.id f).comp (LinearMap.proj s)

theorem barBRComplexToDistinctMap_comm [Fintype ι]
    (φ : (ι → W) →ₗ[R] V) (φ' : (ι → R) →ₗ[R] V) (j : R →ₗ[R] W)
    (hφ : φ.comp (LinearMap.pi fun i => j.comp (LinearMap.proj i)) = φ') (q : ℕ) :
    barBRDiff φ' q ≫ barBRComplexToDistinctMap (V := V) j q =
      barBRComplexToDistinctMap (V := V) j (q + 1) ≫ barBRDistinctDiff φ q := by
  let g : (ι → R) →ₗ[R] (ι → W) := LinearMap.pi fun i => j.comp (LinearMap.proj i)
  refine barBRDiffGen_comm_map
    (fun k => ModuleCat.of R (⋀[R]^k (ι → R)))
    (fun k => ModuleCat.of R (exteriorPowerDistinct R ι W k))
    (extAct φ') (extActDistinct φ)
    (exteriorPower.map 2 φ')
    ((exteriorPower.map 2 φ).comp (exteriorPowerDistinct R ι W 2).subtype)
    (fun k => (exteriorPower.map k g).codRestrict
      (exteriorPowerDistinct R ι W k) (exteriorPower_map_pi_mem_distinct R ι W j k))
    (fun s k α x => Subtype.ext <| by
      change exteriorPower.map k g (extAct φ' s k α x) =
        extAct φ s k α (exteriorPower.map (k + (s.val + 1)) g x)
      rw [extAct_map, hφ])
    (fun x => by
      change exteriorPower.map 2 φ (exteriorPower.map 2 g x) = exteriorPower.map 2 φ' x
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hφ])
    q

/-- Functorial chain map `R(det(φ')) ⟶ R(det(φ))'` (`BS2` L757). -/
noncomputable def barBRComplexToDistinct [Fintype ι]
    (φ : (ι → W) →ₗ[R] V) (φ' : (ι → R) →ₗ[R] V) (j : R →ₗ[R] W)
    (hφ : φ.comp (LinearMap.pi fun i => j.comp (LinearMap.proj i)) = φ')
    [Subsingleton (⋀[R]^3 V)] [Subsingleton (⋀[R]^3 (Module.Dual R V))] :
    barBRComplex φ' ⟶ barBRDistinctSubcomplex φ :=
  ChainComplex.ofHom (barBRComplexToDistinctMap (V := V) j)
    (fun q => by simp [barBRComplex, barBRDistinctSubcomplex, barBRComplexToDistinctMap_comm φ φ' j hφ])

end DistinctSubcomplex

end Lib.General.Algebra.Determinantal
