import sys
from nltk.sem.logic import (LogicParser, ApplicationExpression, NegatedExpression, AndExpression, OrExpression, ImpExpression, AllExpression, ExistsExpression, IndividualVariableExpression, ConstantExpression)

class Sequent:
    def __init__(self, left, right, used_terms=None):
        self.left = list(left)
        self.right = list(right)
        self.used_terms = used_terms if used_terms else {}

    def __str__(self):
        l_str = ", ".join(map(str, self.left)) if self.left else "empty"
        r_str = ", ".join(map(str, self.right)) if self.right else "empty"
        return f"{l_str} |- {r_str}"

class FOLProver:
    def __init__(self):
        # Initialise the parser
        self.parser = LogicParser()
        self.term_counter = 0

    def get_fresh_term(self, sequent):
        existing = self.get_all_constants(sequent)
        while True:
            self.term_counter += 1
            new_term = f"c{self.term_counter}"
            if new_term not in existing:
                return new_term

    def get_all_constants(self, sequent):
        # Identify all individual constants in the sequent
        constants = set()
        for f in sequent.left + sequent.right:
            constants.update(str(c) for c in f.constants())
        # Include a default constant if none exist
        if not constants:
            constants.add("a") 
        return constants

    def prove(self, sequent, depth=0, max_depth=30):
        if depth > max_depth: 
            return False
        
        # === 1. IDENTITY RULE (id) ===
        for f_left in sequent.left:
            if f_left in sequent.right:
                return True
        
        # === 2. NON-BRANCHING RULES ===
        # Right Implication: Gamma |- A -> B, Delta  =>  Gamma, A |- B, Delta
        for i, f in enumerate(sequent.right):
            if isinstance(f, ImpExpression):
                new_right = sequent.right[:i] + [f.second] + sequent.right[i+1:]
                if self.prove(Sequent(sequent.left + [f.first], new_right, sequent.used_terms), depth + 1):
                    return True

        # Left Not: Gamma, ~A |- Delta  =>  Gamma |- A, Delta
        for i, f in enumerate(sequent.left):
            if isinstance(f, NegatedExpression):
                new_left = sequent.left[:i] + sequent.left[i+1:]
                if self.prove(Sequent(new_left, sequent.right + [f.term], sequent.used_terms), depth + 1):
                    return True

        # Right Not: Gamma |- ~A, Delta  =>  Gamma, A |- Delta
        for i, f in enumerate(sequent.right):
            if isinstance(f, NegatedExpression):
                new_right = sequent.right[:i] + sequent.right[i+1:]
                if self.prove(Sequent(sequent.left + [f.term], new_right, sequent.used_terms), depth + 1):
                    return True
        
        # Left And: Gamma, A & B |- Delta  =>  Gamma, A, B |- Delta
        for i, f in enumerate(sequent.left):
            if isinstance(f, AndExpression):
                new_left = sequent.left[:i] + [f.first, f.second] + sequent.left[i+1:]
                if self.prove(Sequent(new_left, sequent.right, sequent.used_terms), depth + 1):
                    return True

        # Right Or: Gamma |- A | B, Delta  =>  Gamma |- A, B, Delta
        for i, f in enumerate(sequent.right):
            if isinstance(f, OrExpression):
                new_right = sequent.right[:i] + [f.first, f.second] + sequent.right[i+1:]
                if self.prove(Sequent(sequent.left, new_right, sequent.used_terms), depth + 1):
                    return True

        # --- 3. BRANCHING RULES ---
        # Right And
        for i, f in enumerate(sequent.right):
            if isinstance(f, AndExpression):
                rem_right = sequent.right[:i] + sequent.right[i+1:]
                if self.prove(Sequent(sequent.left, [f.first] + rem_right, sequent.used_terms), depth+1) and \
                   self.prove(Sequent(sequent.left, [f.second] + rem_right, sequent.used_terms), depth+1):
                    return True

        # Left Or
        for i, f in enumerate(sequent.left):
            if isinstance(f, OrExpression):
                rem_left = sequent.left[:i] + sequent.left[i+1:]
                if self.prove(Sequent([f.first] + rem_left, sequent.right, sequent.used_terms), depth+1) and \
                   self.prove(Sequent([f.second] + rem_left, sequent.right, sequent.used_terms), depth+1):
                    return True

        # Left Implication
        for i, f in enumerate(sequent.left):
            if isinstance(f, ImpExpression):
                rem_left = sequent.left[:i] + sequent.left[i+1:]
                if self.prove(Sequent(rem_left, [f.first] + sequent.right, sequent.used_terms), depth+1) and \
                   self.prove(Sequent([f.second] + rem_left, sequent.right, sequent.used_terms), depth+1):
                    return True

        # === 4. Quantifiers ===
        # Right Forall / Left Exists
        # These need fresh terms
        for i, f in enumerate(sequent.right):
            if isinstance(f, AllExpression):
                t_fresh = self.parser.parse(self.get_fresh_term(sequent))
                instance = f.term.replace(f.variable, t_fresh)
                if self.prove(Sequent(sequent.left, sequent.right[:i] + [instance] + sequent.right[i+1:], 
                                     sequent.used_terms), depth + 1):
                    return True

        for i, f in enumerate(sequent.left):
            if isinstance(f, ExistsExpression):
                t_fresh = self.parser.parse(self.get_fresh_term(sequent))
                instance = f.term.replace(f.variable, t_fresh)
                if self.prove(Sequent(sequent.left[:i] + [instance] + sequent.left[i+1:], 
                                     sequent.right, sequent.used_terms), depth + 1):
                    return True

        # --- 5. Existing Terms (from Quantifiers)
        terms = self.get_all_constants(sequent)
        
        # Left Forall: all x.P(x) |- Delta  =>  all x.P(x), P(t) |- Delta
        for i, f in enumerate(sequent.left):
            if isinstance(f, AllExpression):
                f_key = str(f)
                used = sequent.used_terms.get(f_key, set())
                for t in terms:
                    if t not in used:
                        instance = f.term.replace(f.variable, self.parser.parse(t))
                        new_used = dict(sequent.used_terms)
                        new_used[f_key] = used | {t}
                        # Keep original formula in case branch does not close.
                        if self.prove(Sequent(sequent.left + [instance], sequent.right, new_used), depth + 1):
                            return True
                            
        # Right Exists: Gamma |- exists x.P(x)  =>  Gamma |- exists x.P(x), P(t)
        for i, f in enumerate(sequent.right):
            if isinstance(f, ExistsExpression):
                f_key = str(f)
                used = sequent.used_terms.get(f_key, set())
                for t in terms:
                    if t not in used:
                        instance = f.term.replace(f.variable, self.parser.parse(t))
                        new_used = dict(sequent.used_terms)
                        new_used[f_key] = used | {t}
                        if self.prove(Sequent(sequent.left, sequent.right + [instance], new_used), depth + 1):
                            return True
                            
        return False

def run_formulae(filename):
    prover = FOLProver()

    parser = LogicParser() 
    
    try:
        with open(filename, 'r') as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#"): continue
                try:
                    formula = parser.parse(line)
                    print(f"Testing: {line}")
                    # Initial sequent: empty |- formula
                    result = prover.prove(Sequent([], [formula]))
                    print(f"RESULT: {'PROVED' if result else 'FAILED'}\n")
                except Exception as e:
                    print(f"Error on line '{line}': {e}\n")
    except FileNotFoundError:
        print(f"Error: {filename} not found.")

if __name__ == "__main__":
    run_formulae("benchmark.txt")