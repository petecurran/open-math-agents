"""All even binary exponents strictly below 140 at residual rank at most six."""
from rank_classify import seeds, solve

if __name__=='__main__':
    result=set()
    for a,seed in seeds().items():
        if a>=140:
            continue
        required=(3,) if a>=16 else ()
        visits,solutions=solve(a,seed,6,None,required,even_six=True)
        print(a,visits,solutions,flush=True)
        result.update(solutions)
    assert result=={60,87360}
