# Solve4Me — prototype de faisabilité

Console qui manipule des objets mathématiques **génériques**, raisonne avec une **base de théorèmes** et répond **True / False / Independent / Unknown** en justifiant ses réponses. Ce prototype sert à valider l'architecture ; ce n'est pas encore le produit.

## Lancer

```bash
npm install
npm run build              # → dist/s4m.cjs
node dist/s4m.cjs          # console interactive
node dist/s4m.cjs demo.s4m # exécute un script ligne par ligne
npm test                   # les 5 scénarios de faisabilité (30 étapes)
npm run typecheck
```

Il faut Node 18 ou plus. Giac (calcul formel, WebAssembly) est fourni dans `vendor/` et n'est chargé qu'au premier calcul qui en a besoin.

## Syntaxe

| Unicode | ASCII | |
|---|---|---|
| `Let x ∈ ℝ such that x > 0` | `Let x in RR st x > 0` | déclaration générique avec condition |
| `Let G : Set` | idem | objet générique d'une sorte |
| `Let a := 3` | idem | définition |
| `Assume f is continuous` | idem | hypothèse ajoutée plus tard |
| `x ∈ ℝ ?` | `x in RR ?` | question |
| `why x ∈ ℝ` | idem | question avec preuve |
| `Unset E` | idem | suppression en cascade |
| `factor(x^4 - 4) over ℚ` | `… over QQ` | calcul formel, corps explicite |
| `𝒫(E)`, `𝓕_A(A → B)`, `𝓕(A → B)` | `Pow(E)`, `App(A -> B)`, `Fun(A -> B)` | |
| `∈ ∉ ⊂ ≤ ≥ ≠ ∧ ∨ ¬ ⇒ ∀` | `in notin subset <= >= != and or not => forall` | |
| `ℕ ℤ ℚ ℝ ℂ` | `NN ZZ QQ RR CC` | |

## Architecture

```
src/syntax/s4m.peggy   grammaire (Peggy) : instructions, propositions, termes
src/core/terms.ts      un seul type d'arbre pour objets et propositions ;
                       unification, substitution, affichage
src/core/kb.ts         contexte : objets déclarés, faits avec leur preuve,
                       hypothèses, théorèmes ; cloné à chaque instruction
src/core/deciders.ts   procédures de décision exactes (rationnels, ℕ ⊂ ℤ …)
src/core/prover.ts     chaînage avant (règles « forward »), chaînage arrière,
                       contradictions, décision à quatre valeurs
src/core/witness.ts    recherche de deux exemples (→ Independent)
src/core/engine.ts     exécution des instructions, atomicité, affichage
src/cas/giac.ts        Giac : chargement, traduction, factorisation par corps
theorems/base.s4m      base de théorèmes, écrite en syntaxe S4M
```

### Comment une question est décidée

1. **Calcul direct**, si la proposition ne contient que des nombres : `1/2 ∈ ℕ`, `0 ≤ 1`.
2. **Preuve** par chaînage arrière, à partir des faits et des théorèmes (profondeur 8).
3. **Preuve de la négation**, par exemple `n < 3 ⇒ ¬(3 ≤ n)`.
4. **Raisonnement par l'absurde** : on suppose la proposition dans une copie du contexte ; si le chaînage avant produit une contradiction, c'est False.
5. **Deux exemples** : des valeurs qui respectent toutes les hypothèses, l'une rendant la proposition vraie et l'autre fausse → Independent.
6. Sinon, **Unknown**.

### Ce qui est garanti

- **Atomicité** : une instruction qui échoue (contradiction, nom inconnu, redéclaration) laisse le contexte intact.
- **Contradiction** : détectée dès qu'un fait déduit est faux par calcul, ou dès qu'un fait et sa négation sont établis. Elle est expliquée par la chaîne de déductions.
- **Justifications** : chaque fait garde sa preuve ; `why` l'affiche. Les théorèmes ajoutés par l'utilisateur sont signalés « ADMIS ».

## Limites connues du prototype

- La base contient environ 15 théorèmes : juste ce qu'il faut pour les scénarios.
- Les exemples (Independent) ne sont cherchés que parmi des nombres simples, pour des objets déclarés dans un ensemble de nombres ou un intervalle.
- Pas encore d'ensembles en compréhension, de n-uplets, de relations, de `Group(…)`, ni de vérification par Giac des égalités et inégalités symboliques.
- `Unset` est implémenté, mais pas testé dans les scénarios.
- La console tourne sous Node ; Giac a été validé séparément dans le navigateur, en `file://` et dans un worker.

## Licence

GNU GPL v3, comme Giac (`vendor/`), qui provient du paquet `@basthon/xcas-wasm`. Le fichier `vendor/giac.iife.cjs` est une version légèrement adaptée de ce paquet (module configurable de l'extérieur, binaire passé directement).
