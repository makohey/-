extern long gb_flip_cycle(void);
#define gb_next_rand() (*gb_fptr>=0? *gb_fptr-- : gb_flip_cycle())
extern long *gb_fptr;
extern void gb_init_rand(long seed);
extern long gb_unif_rand(long m);
